# Context (true and complete): runs independent cases of a mathematical computation side by side on the cores of the machine. Nothing to do with cryptography or security.
"""run(function, cases, workers=None, threads=1): function(**case) or function(*case) for every case, each in its own process; the results come in the order of the cases.

What a case prints is collected and shown as one block when the case is finished, so that the blocks of different cases do not mix. A case which fails does not stop the others;
at the end Failed is raised, with .results and .errors. function has to be defined at the top level of a file (not in __main__ of an interactive session), and the calling file
needs the usual 'if __name__=="__main__":'. workers: at most the number of fast cores, and with memory_gb (need of one case) at most what fits into 3/4 of the memory."""
import concurrent.futures as cf, contextlib, io, multiprocessing as mp, os, subprocess, sys, time, traceback
THREADS=("OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS","OMP_NUM_THREADS")
def _sys(name,default):
    try: return int(subprocess.run(["/usr/sbin/sysctl","-n",name],capture_output=True,text=True).stdout)
    except (OSError,ValueError): return default
def cores(): return _sys("hw.perflevel0.physicalcpu",os.cpu_count() or 1)
class Failed(RuntimeError):
    def __init__(s,results,errors): super().__init__("%d case(s) failed: %s"%(len(errors),sorted(errors))); s.results,s.errors=results,errors
def _one(f,case):
    out=io.StringIO(); t=time.time()
    with contextlib.redirect_stdout(out):
        try: r=f(**case) if isinstance(case,dict) else f(*case); e=None
        except BaseException: r=None; e=traceback.format_exc()
    return r,e,out.getvalue(),time.time()-t
def run(f,cases,workers=None,threads=1,memory_gb=None,show=True):
    cases=list(cases); w=workers or max(1,cores()//threads)
    if memory_gb: w=max(1,min(w,int(.75*_sys("hw.memsize",8<<30)/2**30/memory_gb)))
    w=min(w,len(cases)) or 1; old={k:os.environ.get(k) for k in THREADS}; results=[None]*len(cases); errors={}
    try:
        for k in THREADS: os.environ[k]=str(threads)
        with cf.ProcessPoolExecutor(w,mp_context=mp.get_context("spawn")) as ex:
            jobs={ex.submit(_one,f,c):i for i,c in enumerate(cases)}
            for j in cf.as_completed(jobs):
                i=jobs[j]
                try: r,e,out,t=j.result()
                except BaseException as err: r,e,out,t=None,"the process of this case ended: %r"%err,"",0.
                results[i]=r
                if e: errors[i]=e
                if show: sys.stdout.write("--- case %d of %d (%.1f s)%s\n%s%s"%(i+1,len(cases),t," FAILED" if e else "",out,e or "")); sys.stdout.flush()
    finally:
        for k,v in old.items(): os.environ.pop(k,None) if v is None else os.environ.__setitem__(k,v)
    if errors: raise Failed(results,errors)
    return results

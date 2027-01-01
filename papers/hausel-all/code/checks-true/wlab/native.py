# Context (true and complete): compiles and loads the small C helpers of this library for mathematical computations. Nothing to do with cryptography or security.
"""The C files are compiled once per version into ~/Library/Caches/wlab (never into the repository) and loaded from there."""
import ctypes,hashlib,os,pathlib,subprocess,platform,tempfile
HERE=pathlib.Path(__file__).resolve().parent; CACHE=pathlib.Path.home()/"Library"/"Caches"/"wlab"
def load(name,flags=()):
    """the shared library made from <name>.c, or None if this machine cannot build it (then the callers use their slower Python versions)"""
    if platform.system()!="Darwin": return None
    src=(HERE/(name+".c")).read_bytes(); cmd=["/usr/bin/clang","-O3","-ffast-math" if name.endswith("kernels") else "-O2","-mcpu=native","-shared","-fPIC","-framework","Accelerate",*flags]
    key=hashlib.sha1(src+repr((cmd,platform.mac_ver()[0])).encode()).hexdigest()[:16]; lib=CACHE/("%s-%s.dylib"%(name,key))
    if not lib.exists():
        CACHE.mkdir(parents=True,exist_ok=True); fd,tmp=tempfile.mkstemp(dir=CACHE,suffix=".dylib"); os.close(fd)
        r=subprocess.run(cmd+["-o",tmp,str(HERE/(name+".c"))],capture_output=True,text=True)
        if r.returncode: os.unlink(tmp); raise RuntimeError("compiling %s.c failed:\n%s"%(name,r.stderr))
        os.replace(tmp,lib)
    return ctypes.CDLL(str(lib))

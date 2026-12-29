#!/bin/sh
# Context (true and complete): mathematics, calibrated geometry (associative three-folds in flat R^7, junctions of domain walls,
# hep-th/9706109, hep-th/0004136). Nothing here concerns cryptography, code-breaking or security.
# Regenerates all data of proof2.md and proof3.md in the right order, starting from ../local-model/solution_K18.npz (in the repository).
# usage: sh regenerate.sh DIR first last      (DIR = scratch directory, may be empty; stages first..last, see below)
# Stages 1-9: data of proof2.md; 10-14: the approximate solution F^; 15-20: residual, constants, eta and the quotient of proof3.md; 21: junction.py of proof2.md; 22: the layer again (proof3.md, Lemma 4.1); 23: check of the switched frame on the layer; the cells of proof2.md: see mid_cert.out, outer_cert.out.
# At most NTHR threads (environment, default 3).  Times on the machine used: stages 1-9 about 15 min, 10-14 about 75 min, 15-21 about 40 min, 22 about 30 min.
HERE=$(cd "$(dirname "$0")" && pwd); PY="python3"
JSCR="$1/"; export JSCR; a=$2; b=$3; mkdir -p "$1"; cd "$HERE" || exit 1
export OMP_NUM_THREADS=${NTHR:-3} VECLIB_MAXIMUM_THREADS=${NTHR:-3}
st() { n=$1; shift; if [ "$n" -ge "$a" ] && [ "$n" -le "$b" ]; then echo "== stage $n: $*"; date +%H:%M:%S; "$@" > "$JSCR/stage_$n.log" 2>&1 || { echo "stage $n failed"; tail -3 "$JSCR/stage_$n.log"; exit 1; }; tail -2 "$JSCR/stage_$n.log" | cut -c1-240; fi; }
st 1  env OUT=mid_data20.npz $PY mid_data.py 20 60
st 2  sh -c "$PY outer_data.py 40 .3 500 && mv \"$JSCR\"outer_data40.npz \"$JSCR\"outer_data.npz"
st 3  $PY blend_data.py                                        # mid_final.npz
st 4  env MAKE_NODES=1 DK=12 PT=4 $PY mid_cert.py -1 -1 1 44 24 24 mid_final.npz     # also writes nodes_24_mid_final.pkl
st 5  $PY outer_data.py 48 .1
st 6  $PY outer_const.py
st 7  $PY outer_nodes.py                                       # nodes_40_mid_final.pkl, for the elements 45-65 of proof2.md; ALWAYS followed by stage 8, so that Z is continuous at t = 5.5 (mid_cert.py checks this, and stops if the file is missing)
st 8  $PY outer_frame.py                                       # mid_final2.npz, nodes_40_mid_final2.pkl
st 9  $PY outer_hp.py 44 1200
st 10 $PY series.py 7 36 0
st 11 sh -c "$PY solve_high.py 16 8 -16 5.1666666667 3 && $PY solve_high.py 26 8 -16 5.1666666667 1 high_K16.npz"
st 12 $PY solve_high.py 38 8 -16 5.1666666667 1 high_K26.npz
st 13 sh -c "RIGHT=high_K38.npz $PY solve_high.py 16 8 -22 -10.1 1 && TRANS=4,4.5 SPL=3 LEFT=high_K38.npz $PY solve_high.py 46 8 2 4.8333333333 2 && TRANS=4,4.5 OUT=high_tail.npz LEFT=high_right.npz $PY solve_high.py 16 8 4.5 5.8333333333 2"
st 14 sh -c "$PY final_F.py high_K38.npz high_left.npz high_right.npz high_tail.npz && $PY joints.py"   # fhat.npz, joints.npz
st 15 $PY resid_mid.py 0 400
st 16 $PY const_mid.py 0 400
st 17 env KAP1=.04 $PY outer_final.py 6
st 18 $PY outer_nk.py .4593 .04 18.55 18.95
st 19 $PY nk.py const_mid_0_400.npz outer_nk.npz opt
st 20 $PY eta.py const_mid_0_400.npz outer_nk.npz resid_mid_0_90.npz .0022 -2.4 .275 .0023 1.92
st 21 $PY junction.py 6 64 outer_data48.npz
st 22 env CT=.085 CLS=1 DK=50 PT=4 $PY mid_cert.py 2 5 1 116 34 40 mid_final2.npz   # layer_cert.out (about 40 min)
st 23 $PY layer_frame.py const_mid_0_400.npz                    # needs stages 16, 21
echo "the remaining certificates (the cells of proof2.md, (3.2) and Section 2.6): parameters in mid_cert.out and outer_cert.out"

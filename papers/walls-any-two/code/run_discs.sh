#!/bin/sh
# Mathematics (calibrated three-folds, domain walls of hep-th/9706109). Four processes, output discs_1..4.out
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd papers/walls-any-two/code
P=python3
$P -B -I discs.py "[(1.,1/3,240,80,'vac'),(1.,1/3,240,80,'zero')]" > discs_1.out 2>&1 &
$P -B -I discs.py "[(1.,1/3,360,120,'vac'),(1.,1/3,360,120,'zero')]" > discs_2.out 2>&1 &
$P -B -I discs.py "[(1.,.25,300,100,'vac'),(1.,.4,300,100,'vac'),(1.,.2,300,100,'vac'),(1.,.1,300,100,'vac')]" > discs_3.out 2>&1 &
$P -B -I discs.py "[(3.,1/3,300,100,'vac'),(.3,1/3,300,100,'vac'),(1.,.4,300,100,'zero'),(1.,.2,300,100,'zero')]" > discs_4.out 2>&1 &
wait

#!/bin/zsh
# Mathematics (calibrated three-folds, domain walls, hep-th/9706109); nothing here concerns cryptography or security.  Independent strip solver, four processes.
cd papers/walls-any-two/code; p=python3
( $p -B -I strip_solver.py 3 1/3 10,30,100,300,1000,3000 160 40; $p -B -I strip_solver.py 3 1/3 10,30,100,300,1000,3000 260 64 ) > strips_1.out 2>&1 &
( $p -B -I strip_solver.py 1 1/3 3,10,30,100,300,1000 160 40; $p -B -I strip_solver.py 1 1/3 3,10,30,100,300,1000 260 64 ) > strips_2.out 2>&1 &
( $p -B -I strip_solver.py 1 1/4 3,10,30,100,300 260 64; $p -B -I strip_solver.py 1 1/10 3,10,30,100,300 260 64 ) > strips_3.out 2>&1 &
( $p -B -I strip_solver.py 1 2/5 3,10,30,100,300 260 64; $p -B -I strip_solver.py 0.3 1/3 1,3,10,30,100 260 64 ) > strips_4.out 2>&1 &
wait

# arguments of the three runs
cd "$(dirname "$0")"
python3 -B -I so10_ten.py 6 1 0.5 -0.9 -0.9 > so10_ten_a.out 2>&1
python3 -B -I so10_ten.py 2 5 0.3 -0.9 0.9 > so10_ten_b.out 2>&1
python3 -B -I so10_ten.py 2 5 0.1 -0.9 0.9 > so10_ten_c.out 2>&1

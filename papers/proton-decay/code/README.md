Context (true and complete): mathematical physics, proton decay in M-theory on manifolds of G2 holonomy. Nothing here concerns cryptography or security.

Programs of the paper "The lifetime of the proton in M-theory on manifolds of G2 holonomy". Run each in this folder with Python 3, numpy, scipy and mpmath; the output goes to the screen. Programs not listed here take no parameters.

| Program | Parameters | Output |
|---|---|---|
| oneloop.py | 1.0 0.8 0.65 (grid steps); environment variable GRADQ = q, default 1 | oneloop.out, oneloop_q*.out |
| direct.py | q, step in space, step in ln t: 1 .15 .5 | direct_q1.out; direct_q0.25.out, direct_q0.03.out; direct_q1_coarse.out with 1 .2 .4 |
| small_angle.py | grid step 0.1, 0.067, 0.05 | small_angle_*.out |
| unequal_angles.py | m1, grid step | unequal_angles_m1_step.out |

common.py, engine.py and eikonal_high.py are used by the others.

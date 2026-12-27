"""Cross-check V36 with the exact limit, perturbation and V35 outward shooting."""
from math import exp, sqrt, isfinite
from pathlib import Path
from scipy.integrate import quad
import numpy as np
from ssz_v36_mass_family import run, LSTAR, VALUES

def events(L):
    return run(L, 'DOP853', 2e-13, 2e-15, .002)

def numbers(pair):
    ph, ms = pair
    return [ph[1], ph[2], ms[1], ph[3]]

for L in VALUES:
    for x in events(L):
        if x is not None:
            assert all(map(isfinite, x)) and 0 < x[0] <= 1.5
w = (3-sqrt(5))/4
np.testing.assert_allclose(numbers(events(0)), [2*exp(.5),2*exp(1),exp(w)/w,1],rtol=1e-10)
rows = Path(__file__).parent.joinpath('../ssz-v35/orbits.txt').read_text().splitlines()
ref = {r.split()[0]:float(r.split()[3]) for r in rows if r.startswith(('R_', 'impact ', 'Lambda_Omega '))}
print(ref)
np.testing.assert_allclose(numbers(events(LSTAR)),[ref['R_ph'],ref['impact'],next(v for k,v in ref.items() if k.lower()=='r_isco'),ref['Lambda_Omega']],rtol=1e-8)
Y = quad(lambda t:(2.5-t)*exp(-2*t)*t**4,0,.5)[0]
for L in [.1,.05,.025]:
    slope = (events(L)[0][2]/(2*exp(1))-1)/L**2
    print(L,slope,-2*Y)
    assert abs(slope+2*Y) < .001*L**2

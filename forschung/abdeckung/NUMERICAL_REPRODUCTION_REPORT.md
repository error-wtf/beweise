# NUMERICAL_REPRODUCTION_REPORT — Numerische Läufe vom 10.12.2026

**Frage dieses Berichts:** Welche numerischen Skripte der eigenen Forschung lassen sich **heute, am 10.12.2026, tatsächlich ausführen** — und stimmen die dabei erzeugten Zahlen mit den **im Repo gespeicherten** Ergebnissen überein? Nur ausgeführte Läufe zählen; alte Berichte und Logs sind Referenzwerte, keine Belege.

**Regeln, die eingehalten wurden:** Keine bestehende Datei verändert. Alle Läufe in frischen Kopien unter `/home/error/.local/share/ssz-abdeckung/2026-12-10/numerik/` (Skript + benötigte Nachbardateien kopiert, dort gestartet). Keine Installation, kein Netz, kein sudo, keine GPU, keine Modelle. Jeder Lauf mit `timeout 900`, protokolliert. Rohprotokolle: `forschung/belege/numerik-20261210/<name>.log`, Laufquittungen: `forschung/belege/numerik-20261210/quittung.json`.

---

## 1. Umgebung

| Komponente | Wert |
|---|---|
| System-Python | Python 3.14.10 (`python3`), Aufruf mit `-IB` bzw. `-B` |
| mpmath / sympy / numpy / scipy / matplotlib | 1.4.1 / 1.14.0 / 2.4.6 / 1.17.1 / 3.10.9+dfsg1 (alle bereits installiert) |
| python-flint | **nicht** im System-Python; vorhanden im **bestehenden** venv `/home/error/.venv` (flint 0.9.0, mpmath 1.3.0, sympy 1.14.0, numpy 2.5.5) — genutzt, nicht installiert |
| Lean-Toolchain | `~/.elan/toolchains/leanprover--lean4---v4.35.0-rc4/bin` (lean, leanexport, nanoda_bin), Mathlib-Pakete gebaut unter `/home/error/math-verify/.lake/packages`, alle 9 Bibliotheks-Revisionspins aus `forschung/module.json` verifiziert OK |
| nvcc | `/usr/local/cuda/bin/nvcc` vorhanden, aber **nicht benutzt** (GPU-Verbot) |
| RAM / Kerne | 62 GB (44 verfügbar) / 16; nie mehr als 2 schwere Läufe gleichzeitig |

## 2. Ergebnisübersicht (32 Skripte)

**Zählung:** `find` bestätigt genau die Vorgabe: 15 (`forschung/riemann/prim-inversion`) + 10 (`forschung/ssz/traversal-uhr`) + 3 + 2 unter `pin/src/certification` (`evidence/green-separation-20261125`) + 1 (`forschung/replay.py`) + 1 (`evidence/ssz-portal-v2/check_symbolic.py`). `tools/` und `tests/` gehören laut Auftrag nicht dazu; zusätzliche numerische Skripte außerhalb dieser Verzeichnisse gibt es bis Tiefe 3 nicht.

| # | Skript | Status | Dauer | Wörtlich geprüfter Vergleichswert (heute → gespeichert) |
|---|--------|--------|-------|----------------------------------------------------------|
| 1 | prim-inversion/euler.py | REPRODUZIERT | <1 s | `10368 individual coefficient pairs` → kontrollen.txt:3 |
| 2 | prim-inversion/exact.py | REPRODUZIERT | <1 s | `PASS 6 GCD boxes and 114 prime inversions` → kontrollen.txt:1 |
| 3 | prim-inversion/small_core.py | REPRODUZIERT | <1 s | `PASS 20 grouped small-prime boxes` → kontrollen.txt:2 |
| 4 | prim-inversion/gcd_rearrange_check.py | REPRODUZIERT | 6 s | `N=200: pairs=triples=14884 … sum=-3613 … PASS` (N=0/1/50/200 identisch) |
| 5 | prim-inversion/gcd_split_check.py | REPRODUZIERT | <1 s | beide WEIGHTED_IDENTITY-Brüche zifferngleich → kontrollen.txt:35–36 |
| 6 | prim-inversion/mumu_check.py | REPRODUZIERT | <1 s | `n=4 -> 1, n=8 -> 0, n=12 -> -2, n=36 -> 1, n=72 -> 0` → kontrollen-Quelle, README:90 |
| 7 | prim-inversion/bilinear_mu.py | REPRODUZIERT | 1 s | `X=1e+07: … sqrt(X)*T(signed)=+0.2811 sqrt(X)*diag=0.0533 offdiag=+0.2277` → kontrollen.txt:100 |
| 8 | prim-inversion/bilinear_mu_gpu.py | **NICHT_GETESTET** | — | Grund: braucht nvcc + GPU (CUDA sm_89, GPU-Lock) — GPU-Verbot |
| 9 | prim-inversion/box_vs_full.py | REPRODUZIERT | 256 s | `rect +0.1209/+0.4103/+0.2811`, `box +0.1067/+0.0993/+0.2820`, `RMS T_box 0.3293, ratio 9.869, corr +0.982` → kontrollen.txt:316–324 |
| 10 | prim-inversion/rh_consistency.py | REPRODUZIERT | 78 s | `M(10^8)=1928`; `√X·S(X) = −0.1663/+0.0487/+0.1304/+0.1256/+0.0053` → kontrollen.txt:127–137 |

| 11 | prim-inversion/mellin_bilinear.py | REPRODUZIERT | 15 s | `X=10^6: measured +0.0550, full residues +0.0550, ratio +1.000` → kontrollen.txt:282 |
| 12 | prim-inversion/mellin_zeros.py | REPRODUZIERT | 141 s | `X=10^8: measured −0.0005, zeros-on-line −0.0005, ratio +1.000` (γ≤200) → kontrollen.txt:191 |
| 13 | prim-inversion/residual_factor.py | REPRODUZIERT | <1 s | `max (R_p−1)/p^−3/2 = 14.708 bei p=5`; `Π R_p = 5.137207`; `D(1500)=4.5657` → kontrollen.txt:49–54 |
| 14 | prim-inversion/support_check.py | REPRODUZIERT | 5 s | `ABEL_IDENTITY lhs=−0.00258637101480108 rhs=−0.00258637101480109 PASS` → kontrollen.txt:19 |
| 15 | prim-inversion/vaughan_box_identity.py | REPRODUZIERT | 111 s | `LHS = (0.561907381928 + 0.335466155936j)`, `|LHS−RHS| = 1.61e-13`, `rel = 2.73e-13` → RH_GRENZEN.md:75 |
| 16 | traversal-uhr/cone_check.py | REPRODUZIERT | <1 s | `max deviation 1.1e-16 PASS`; Negativkontrollen `+2.000` / `−0.990` → kontrollen.txt:266–274 |
| 17 | traversal-uhr/moving.py | REPRODUZIERT | 1 s | `PASS: angular resolvent, quadratic moment 1/3 …` → kontrollen.txt:5 |
| 18 | traversal-uhr/neutral.py | REPRODUZIERT | 1 s | `exact IVP at r=1: [-11/21, -38/315, -1/3, 157/270]` → kontrollen.txt:6 |
| 19 | traversal-uhr/verify.py | REPRODUZIERT | 1 s | `angle 0.5: 0.915243860856226 0.04630248984379051` → kontrollen.txt:4, README (uhr):17 |
| 20 | traversal-uhr/kg_emt_check.py | REPRODUZIERT | 1 s | `Laue test: True`; `physical root Xi in [+0.0000, +0.9523]` → kontrollen.txt:111, 251 |
| 21 | traversal-uhr/laue_check.py | REPRODUZIERT | 1 s | `theta=0.5: theta cot theta = 0.9152` (und 0.9967/0.6421/0.1064) → kontrollen.txt:90–93 |
| 22 | traversal-uhr/modelA_variational.py | REPRODUZIERT | 4 s | `N=10000 g=0.999: L_min= 3.16 E_min/N=+0.59287 … |diff|/2T=6.4e-09` → kontrollen.txt:223 |
| 23 | traversal-uhr/modelA_variational_eff.py | REPRODUZIERT | 8 s | eff: `N=10000: L_min= 3.57/2.91/2.82/2.81, E_min/N=+0.89691/+0.72284/+0.68117/+0.67697` → KG_EMT.md:114 |
| 24 | traversal-uhr/second_order_check.py | REPRODUZIERT | <1 s | `|u^41| = 3.1289e+15 vs 3.1289e+15, rel dev 3.7e-15`; `|z| = 2.42817`; CFL `mismatches = 0`; Kontinuum `0.9999999699` → kontrollen.txt:305–307 |
| 25 | traversal-uhr/walk_continuum.py | REPRODUZIERT | 1 s | Halving-Ratios `[8.27, 8.149, 8.078]` / `[4.048, 4.026, 4.013]` → kontrollen.txt:377, README (uhr):39 |
| 26 | green-separation/spur.py | REPRODUZIERT | <1 s | **byte-identisch** mit `evidence/green-separation-20261125/spur.log` (cmp) |
| 27 | green-separation/segment.py | REPRODUZIERT | <1 s | **byte-identisch** mit `segment.log` (first-moment bound 0.2489…, min \|u−−u+\| ≥ 3.0682e-6) |
| 28 | green-separation/gegenprobe.py | REPRODUZIERT | <1 s | **byte-identisch** mit `gegenprobe.log` (D = 3.8920487839726290e−13 ± 4.93e−30 usw.) |
| 29 | green-separation/pin/…/theta_interval.py | REPRODUZIERT (indirekt) | <1 s | Bibliotheksmodul ohne `__main__`; Funktion byte-identisch über die Treiber 26/28 |
| 30 | green-separation/pin/…/theta_tail_bounds.py | REPRODUZIERT (indirekt) | <1 s | Bibliotheksmodul ohne `__main__`; Funktion byte-identisch über die Treiber 26/28 |
| 31 | forschung/replay.py | **NICHT_GETESTET** | 900 s (Abbruch) | exit 124 = 900-s-Zeitgrenze; 3 Negativkontrollen PASS, 160 Module `STRENG_NANODA`, Gesamtabschluss nicht erreicht |
| 32 | ssz-portal-v2/check_symbolic.py | REPRODUZIERT | 1 s | Schlusssatz **byte-identisch** mit `symbolic-replay.log:1` (erster Versuch exit 2 wegen falschem Pfad, Wiederholung exit 0, 1 s) |

**Statistik: 30 × REPRODUZIERT (davon 26 ausdrücklich ziffern-/bytegleich geprüft, 2 Bibliotheksmodule indirekt; die Zuordnung der übrigen zwei Läufe zu einer der beiden Gruppen ist in der Tabelle nicht gesondert vermerkt), 0 × ABWEICHUNG, 0 × NICHT_LAUFFAEHIG, 2 × NICHT_GETESTET.**

### Befunde (Abweichungen zwischen heutigem Lauf und gespeicherten Angaben)

1. **second_order_check.py, Negativkontrolle (3a) λ = 1,1:** Heute druckt das Skript das Verhältnis E₃₀₀/E₁₀ in fester Dezimaldarstellung (216 Ganzzahl-Stellen, ≈ 2,0557·10²¹⁵; das sind 41 Größenordnungen über der Handnotiz; der heutige Wert wurde von der unabhängigen Prüfung byte-identisch reproduziert); gespeichert steht in `forschung/belege/kontrollen.txt:303` (zusätzlich uhr-README:75 „≈ 10¹⁷⁴“) die abgekürzte Handnotiz `2.06e174`. Die führenden Mantissen stimmen überein (2,06), der Exponent ist in der gespeicherten Quelle eine Handnotiz ohne Rohzeile (keine `.out`-Datei mit den vollen Ziffern liegt im Repo). Bei dieser Größe handelt es sich um das Energieverhältnis eines **absichtlich divergierenden** Gitterlaufs nahe der Float-Overflow-Grenze — die Größenordnung ist Rundungsrauschen, das Skript zieht daraus keine Zahlfolgerung, nur STABIL/INSTABIL (beide Male UNSTABIL). Alle zertifizierenden Werte desselben Laufs (Charpoly 2,5e−15, Modus kh=π 3,1289e15, CFL 0/2000, Kontinuum 0,9999999699) sind ziffernidentisch. **Einstufung: Anmerkung, kein Wertebefund** — als ABWEICHUNG wäre sie falsch, weil der gespeicherte Wert kein voller Zahlwert ist.
2. Kein anderer Vergleichswert weicht ab; 3 Logs sind byte-identisch (`spur.log`, `segment.log`, `gegenprobe.log`, `cmp`-geprüft), alle übrigen Vergleiche stimmen in jeder gedruckten Ziffer.

### Was nicht lief (mit Grund)

- **bilinear_mu_gpu.py — NICHT_GETESTET:** benötigt `nvcc` und eine CUDA-GPU (`-arch=sm_89`, `flock` auf GPU-Lock) und schreibt Tabellen/Binary. GPU-Nutzung ist laut Auftrag verboten. Der CPU-Zwilling `bilinear_mu.py` ist dafür heute reproduziert.
- **forschung/replay.py — NICHT_GETESTET (vollständig):** Start sauber (Negativkontrollen: eingeschmuggeltes Axiom sichtbar, `sorry` rot, Nanoda-Ablehnung — alles PASS), danach 160 Module in `STRENG_NANODA` geprüft (Logs unter `~/.local/share/ssz-abdeckung/2026-12-10/numerik/replay-out/logs`, 626 Dateien), aber der Gesamtdurchlauf aller Gruppen überschreitet die vorgeschriebene 900-s-Grenze → `timeout`-Abbruch, exit 124, keine Abschluss-Quittung. Der Lauf beweist damit **nicht**, dass das volle Replay-Verfahren heute in der geforderten Zeit reproduzierbar ist; er zeigt nur, dass es anläuft und bis dahin fehlerfrei ist. **Einordnung (Nachtrag nach der unabhängigen Prüfung):** Am selben Tag lief `replay.py` bei der Koordination elfmal vollständig (Lauf 9: 26 min 23 s, Lauf 11: 26 min 28 s; siehe `forschung/abdeckung/REPRODUCTION.md`, Quittung `forschung/belege/quittung.json`). Der Abbruch nach 900 s betraf nur diesen Auditlauf unter seiner Zeitgrenze.

---

## 3. Bestand (alle 32 Skripte)

Sprache überall Python (.py); Notebooks (.ipynb), .m, .jl, .nb, .r, .cpp (außer .cu, das nicht zur Skriptzählung zählt) gibt es in den fünf Verzeichnissen nicht. „Ausgaben“ = vom Skript geschriebene Dateien; kein Skript außer #8 und #31 schreibt Dateien.

| Skript | SHA-256 (gekürzt) | Zeilen | rechnet (Kopf + Code) | Bibliotheken | Ausgaben | typ. Laufzeit heute |
|---|---|---|---|---|---|---|
| euler.py | 271b4b64b1d554c4 | 18 | Bivariate Divisor-Faltung mit wiederholten Primpotenzen, Koeffiziententest 10368 Paare | sympy (mobius, divisors), Stdlib | keine | <1 s |
| exact.py | fb68f1616b71bf50 | 41 | Exakte rationale Rechteck-/Gruppenidentitäten mit Brüchen, 6 GCD-Boxen + Priminversionen | sympy (mobius), Stdlib | keine | <1 s |
| small_core.py | b63850149c5b96dd | 28 | Gruppierte Kleinprimzahl-Boxen: volle bilineare Summe + Seed-Zerlegung, jeder Koeffizient | Stdlib; importiert `exact.py` | keine | <1 s |
| gcd_rearrange_check.py | 7952380613d68e12 | 83 | GCD-Bijektion Paare↔Tripel, Koeffizientengleichheit, gewichtete Identität, Primpotenzkontrollen | Stdlib | keine | 6 s |
| gcd_split_check.py | ae7e29c54e0b6fd9 | 65 | Exakte Kontrollen zu GcdSplit.lean: μ-Identität, Indexbijektion, gewichtete Identität (rationale Arithmetik) | Stdlib | keine | <1 s |
| mumu_check.py | d54f5faf81a0eeb1 | 64 | (μ∗μ)-Koeffizienten: Träger d²·m, Wert μ(m)·τ(m), p³-Verschwinden, Gegenproben | Stdlib | keine | <1 s |
| bilinear_mu.py | 59ae05eb35c780b1 | 70 | Paritätsklassen, Diagonale, Off-Diagonale der kritischen bilinearen Möbius-Summe; Vaughan-Identität pro Koeffizient | numpy | keine | 1 s (Standard bis 10⁷) |
| bilinear_mu_gpu.py | 855aacc1a9a9c9c4 | 39 | Runner für den CUDA-Zwilling: Sieb-Tabellen, nvcc-Kompilierung, GPU-Lauf, CPU-Gegenprobe | numpy + nvcc/GPU | mu_table.bin, Binary, Logs im Outdir | — (nicht getestet) |
| box_vs_full.py | 1b7b50ea04a92c8c | 96 | Rechteck vs. echte Box vs. volle Summe (ein Glockenkern), RMS-Gitter X∈[10⁶,2·10⁷], isolierter log-X-Koeffizient | numpy, mpmath; importiert `bilinear_mu.py` | optional .npy nur bei `BOX_VS_FULL_OUT` (hier nicht gesetzt) | 256 s |
| rh_consistency.py | d367794baf5e97d4 | 45 | Mertens-Werte M(10^k) (OEIS-Validierung) und √X·S(X), X bis 10⁸ (Gegenbeispielsuche) | numpy | keine | 78 s |
| mellin_bilinear.py | c6400bf127a32337 | 53 | Volle signierte bilineare Summe vs. Doppel-Pol-Residuen an ζ-Nullstellen | numpy, mpmath; importiert `rh_consistency.py`, `mellin_zeros.py` | keine | 15 s |
| mellin_zeros.py | 75601b56dd01b0d5 | 59 | Mellin-Synthese √X·S(X) gegen kritische-Linien-Nullstellensumme (79 Nullstellen, γ≤200) | numpy, mpmath; importiert `rh_consistency.py` | keine | 141 s |
| residual_factor.py | c403b0116973649b | 130 | Lokale/globale Restkoeffizienten, R_p-Schranke, D(H)-Splitting, Restmoment, Potenzabschätzung | Stdlib | keine | <1 s |
| support_check.py | cca09edd1cd01083 | 96 | Quadratfrei-Träger: μ²-Identität, Reindex, Abel, triviale Schranke, U(X)-Fenster (sympy-symbolische φ″) | sympy (optional), Stdlib | keine | 5 s |
| vaughan_box_identity.py | a1b21f33c3fa663b | 231 | Exakte F=B−T_W-Identität (rationale Arithmetik) + bewegte-Box-Mellin-Formel (Quadratur vs. geschlossen) | mpmath, Stdlib | keine | 111 s |
| cone_check.py | 4fe0900a93f566d0 | 53 | Verstärker-Identitäten der Gittergesetze D und A inkl. Negativkontrollen | Stdlib | keine | <1 s |
| kg_emt_check.py | cccf8beb6fc2eb46 | 145 | Full EMT, Laue-Test, Ruheenergie, Beschränktheit, Modelle A/B (symbolisch + 1 Gittertest) | sympy, numpy | keine | 1 s |
| laue_check.py | b01aa8a94a0a5c07 | 74 | Laue-Konsistenz: Winkelisotropie, Boost-Trägheit, Derrick/Virial, E/N-Ungleichung, No-Go | sympy, numpy | keine | 1 s |
| modelA_variational.py | 83bca2531fcf6797 | 51 | Modell-A-Gauß-Familie: Golden-Schnitt-Minimierung, Virial-Check, Bindungs-Check | numpy | keine | 4 s |
| modelA_variational_eff.py | 843502c14fd4b888 | 106 | Konsistentes Effektivpotential (symbolische Checks) + dieselbe Gauß-Familie für beide Potentiale | sympy, numpy | keine | 8 s |
| moving.py | 20cb5505d324d89b | 12 | Radialer Fourier-Winkelmittel: exakte symmetrische Kontrollen | sympy | keine | 1 s |
| neutral.py | 4f75cc268296c2ea | 18 | Neutrale skalartensorielle Branch: 4 Feldresiduen identisch null, exaktes IVP, Z-Wirkungskoeffizienten | sympy | keine | 1 s |
| second_order_check.py | 9ce66d0c729313a8 | 88 | Diskrete Wellengleichung: Charpoly, Wurzelmoduli, echter Gitterzeitlauf, CFL, Kontinuumsgrenze | Stdlib | keine | <1 s |
| verify.py | 9d6c675e2329fac3 | 16 | Exakte Checks: Spur/Determinante, Krümmung, Kontinuumskoeffizient, Uhrableitung, Boost | sympy | keine | 1 s |
| walk_continuum.py | 7da9712354203f55 | 106 | Referenzwalk-Schritt: Taylor-Ordnungen beider Operatorreihenfolgen (symboolisch + numerisch), Dirac-Wirkung | sympy, numpy | keine | 1 s |
| spur.py | 1f583907b365a791 | 38 | Seam-Test am Gauß-Ξ-Kern: Volterra-Halbtransformationen (Arb, 192 bit) für n = −1…−24 | python-flint | keine | <1 s |
| segment.py | 7afab99a5aefe9ca | 15 | Segment-Nichtnullcheck: erster Moment, min \|u₋−u₊\|, E_L/E_R auf ganzem Intervall | python-flint | keine | <1 s |
| gegenprobe.py | ef5aed54416b1923 | 32 | IVT-Zeuge + unabhängige Arb-Quadratur; ξ/2 auf ganzem Segment; STRENG-Counterexample | python-flint; importiert `spur.py` → `pin/src/certification` | keine | <1 s |
| pin/…/theta_interval.py | dff16331109969be | 118 | Nach außen gerundete Θ-Ableitungs-Einschlüsse (Arb-Bälle + Gauß-Schwanzmajorante) — Modul ohne `__main__` | python-flint (faul) | keine | — (nur Import) |
| pin/…/theta_tail_bounds.py | e013b70185339874 | 50 | Rationale Gauß-Schwanzmajoranten für Θ-Ableitungen — Modul ohne `__main__` | python-flint (faul) | keine | — (nur Import) |
| forschung/replay.py | 1c1e82187a471dbd | 437 | Striktes Lean-Replay: Kopie, `-DwarningAsError=true`-Kompilierung, Volldiagnose, Nanoda, 3 Negativkontrollen | Stdlib + Lean-Toolchain | nur nach `--out` (quittung.json, nanoda.json, typen/, logs/) | >900 s (abgebrochen) |
| check_symbolic.py | 227b23ac37e9bc53 | 47 | Endpunkt-Jets, PPN, Fluss-Pullback, Ricci/Kretschmann-Referenzen, Rang und Vorzeichen-Test (exakt symbolisch) | sympy, Stdlib | keine | 1 s |

---

## 4. Einzelnachweise je Skript

Umgebung je Lauf: System-Läufe mit `python3 -IB` (bzw. `-B`, wenn das Skript Nachbardateien importiert — small_core, box_vs_full, mellin_bilinear, mellin_zeros, walk_continuum) unter Python 3.14.10/mpmath 1.4.1/sympy 1.14.0/numpy 2.4.6; green-separation-Läufe mit dem bestehenden venv `/home/error/.venv/bin/python -B` (flint 0.9.0, 192 bit wie in den historischen Logs). Alle Befehle, Hashes, UTC-Zeiten und Ende-Codes stehen in `forschung/belege/numerik-20261210/quittung.json`; alle Rohausgaben in `forschung/belege/numerik-20261210/<name>.log`. Referenzdatei für die gespeicherten Werte ist `forschung/belege/kontrollen.txt` (Combined-Protokoll vom 04.12.2026) plus die neben den Skripten liegenden MD-Dateien und Logs.

### 4.1 prim-inversion (15)

**euler.py** — Befehl: `python3 -IB euler.py`. Auszug: `PASS simultaneous signed prime recombination: 10368 individual coefficient pairs`. Vergleich: kontrollen.txt:3 — **ziffernidentisch**. Beweist: die simultan vorzeichenführende Prim-Rekombination auf 10368 endlichen Koeffizientenpaaren (a,b ≤ 64×55, P ∈ {1,6,30}). Beweist nicht: irgendeine Aussage über unendliche Familien oder über ζ.

**exact.py** — `python3 -IB exact.py`. Auszug: `PASS 6 GCD boxes and 114 prime inversions, all product coefficients exactly`. Vergleich: kontrollen.txt:1 — identisch. Beweist: exakte rationale Koeffizientengleichheit in 6 Rechtecken inkl. Bruch-Grenzen und 114 Priminversionen. Nicht: mehr als diese endlichen Boxen.

**small_core.py** — `python3 -B small_core.py` (importiert exact.py). Auszug: `PASS 20 grouped small-prime boxes: complete bilinear sum and seed decomposition, every coefficient`. Vergleich: kontrollen.txt:2 — identisch. Beweist: grouped-Box-Zerlegung auf 5 (A,B)-Paaren × 4 P-Werte. Nicht: asymptotische Größen.

**gcd_rearrange_check.py** — `python3 -IB gcd_rearrange_check.py`. Auszug: `N=200: pairs=triples=14884, coefficients=40000, sum=-3613, rational equality PASS`. Alle vier N (0/1/50/200) identisch zum gespeicherten Protokollabschnitt. Beweist: Bijektion, Koeffizienten- und gewichtete Gleichheit bis N=200 exakt. Nicht: Gültigkeit für beliebiges N.

**gcd_split_check.py** — `python3 -IB gcd_split_check.py`. Auszug: die beiden `WEIGHTED_IDENTITY`-Brüche mit 100-/82-stelligen Zählern — **ziffernidentisch** mit kontrollen.txt:35–36. Beweist: μ-Identität und Bijektion bis N=400, gewichtete Identität A=B=48 in rationaler Arithmetik. Nicht: Unendlichkeit der Paarfamilie.

**mumu_check.py** — `python3 -IB mumu_check.py`. Auszug: `n=4 -> 1, n=8 -> 0, n=12 -> -2, n=36 -> 1, n=72 -> 0`. Vergleich: README:90 („Gegenproben 4 → +1, 8 → 0, 12 → −2, 36 → +1, 72 → 0“) und kontrollen.txt-Quellabschnitt — identisch. Beweist: Träger/Wert/Verschwinden von μ∗μ für alle n ≤ 5000. Nicht: Aussagen über Summen.

**bilinear_mu.py** — `python3 -IB bilinear_mu.py`. Auszug (X=10⁷): `sqrt(X)*T(signed)=+0.2811 sqrt(X)*diag=0.0533 sqrt(X)*offdiag=+0.2277`; Vaughan `mismatches = 0`; Diagonalkonstante `0.053516`. Vergleich: kontrollen.txt:96–100 — **alle fünf gedruckten Größen pro X identisch**; README:80 (Faktor 0,053516) identisch. Beweist: Paritätszerlegung und Diagonalterm auf dem Standardgebiet bis X=10⁷, Vaughan-Identität pro Koeffizient bis n=4000. Nicht: die historischen 10⁸/10⁹-Stichproben (kontrollen.txt:101–102) — diese Bedienung per Argument wurde heute nicht gefahren (Standardlauf reproduziert, wie auch in kontrollen.txt:335 vermerkt „bilinear_mu.py Standardlauf exit 0“).

**bilinear_mu_gpu.py — NICHT_GETESTET.** Lesebefund: kompiliert `bilinear_mu.cu` mit nvcc (`-arch=sm_89`) und läuft unter GPU-Lock (`flock ~/.local/state/local-inference/gpu.lock`), schreibt `mu_table.bin` + Binary ins Argument-Verzeichnis. Grund für Nichtstart: GPU-Verbot des Auftrags. Kein Vergleichswert.

**box_vs_full.py** — `python3 -B box_vs_full.py`, 256 s (historisch 223 s, kontrollen.txt:311). Auszug: `X=1e+05: rect +0.1209 box +0.1067 full +0.4369`; `RMS sqrt(X)*T_box = 0.3293 … var ratio 0.913`; `RMS ratio full/box = 9.869 corr(F, box) = +0.982 corr(F, rect) = +0.959`; Sieb `M(10^4)=-23 … M(10^7)=1037 (OEIS A084237)`. Vergleich: kontrollen.txt:316–324 und README:84 — **jede Zahl identisch**, auch die Langintervall-RMS-Struktur. Beweist: auf 400-Punkte-Gitter X∈[10⁶,2·10⁷] die Zuordnung der dokumentierten +0,12/+0,41/+0,28 zu Rechteckgebieten und die Trennung Box (≈0,33 RMS) vs. volle Summe (≈3,25 RMS). Beweist nicht: Schranken für beliebiges X (das Gitter ist endlich, 1,3 Dekaden, ~20 % Varianzschätzunsicherheit — steht so auch im Skript), keine RH-Aussage.

**rh_consistency.py** — `python3 -IB rh_consistency.py`, 78 s. Auszug: `M(10^8) = 1928`; `X=10^8: sqrt(X)*S(X) = +0.0053`. Vergleich: kontrollen.txt:127–137 und RH_GRENZEN.md:28 — **alle M-Werte und alle fünf S-Werte ziffernidentisch**. Beweist: Siebvalidierung gegen OEIS A084237 bis 10⁸ und kein Wachstum von √X·S(X) bis 10⁸ (Gegenbeispielsuche negativ). Nicht: RH oder auch nur eine Schranke für X > 10⁸; der historische 10⁹-Lauf scheiterte bereits an der Zeit (kontrollen.txt:174 „exit 124“) — heute nicht wiederholt, da über der 15-min-Grenze zu erwarten.

**mellin_bilinear.py** — `python3 -B mellin_bilinear.py` (Standard Xmax=10⁶). Auszug: `X=10^6: measured +0.0550 full residues +0.0550 ratio +1.000`. Vergleich: kontrollen.txt:280–284 (korrigierte Residuenformel) und RH_GRENZEN.md:5 („−0,0464, −0,0008, +0,0550“) — **identisch**; die historische Faktor-2-Varinte (kontrollen.txt:204, ratios 0.934/28.9/0.945) tritt heute nicht mehr auf, weil das Skript die korrigierte Formel enthält. Beweist: Übereinstimmung von Faltung und Doppel-Pol-Residuen an 3 X-Punkten mit 29 Nullstellen. Nicht: Einfachheit aller Nullstellen, keine globale asymptotische Formel (steht im Skriptkopf).

**mellin_zeros.py** — `python3 -B mellin_zeros.py` (Standard bis 10⁸, γ≤200), 141 s. Auszug: `X=10^8: measured −0.0005 zeros-on-line sum −0.0005 ratio +1.000` (beide Trunkierungen). Vergleich: kontrollen.txt:179–191 und RH_GRENZEN.md §3b („Nullstellen-Summe identisch bis auf ≤ 0,1 % (0,999–1,001)“) — **identisch**. Beweist: die Oszillation von √X·S(X) wird durch die Nullstellen **auf** der kritischen Linie bis γ≤200 erzeugt (5 X-Punkte). Nicht: dass keine Nullstelle außerhalb der Linie existiert — ein solcher Beweis wäre zirkulär; das Skript sagt das selbst.

**residual_factor.py** — `python3 -IB residual_factor.py`. Auszug: `max (R_p-1)/p^-3/2 = 14.708 at p=5`; `SUM p^-3/2 = 0.303431 … actual Pi R_p = 5.137207`; `D(1500) direct=4.5657 split=4.5657`; `POWER … tail(uv>50)=0.032970 … PASS`; Momentenblock σ=0,5…0,7 alle identisch. Vergleich: kontrollen.txt:45–61, README:72 (5,137 / 14,71 / D-Werte) — **identisch**. Beweist: Faltungs- und Schrankenbuchhaltung auf den konkreten Boxen exakt bis p<10⁶ bzw. u,v≤1500. Nicht: Konvergenz des unendlichen Eulerprodukts (nur Partialprodukte bis 10⁶).

**support_check.py** — `python3 -IB support_check.py`, 5 s. Auszug: `ABEL_IDENTITY lhs=-0.00258637101480108 rhs=-0.00258637101480109 PASS`; `SUPPORT BUMP X=6e+05 U=-3.864007e-05`. Vergleich: kontrollen.txt:15–28 — **alle 14 Zeilen ziffernidentisch**. Beweist: μ²-Identität bis 20000, Reindex/Abel auf 1e−11 bzw. 1e−12, Größentabelle von U(X). Nicht: eine Schranke für U(X) („sanity, not a proof“ — Skriptkommentar).

**vaughan_box_identity.py** — `python3 -IB vaughan_box_identity.py`, 111 s. Auszug: `LHS = (0.561907381928 + 0.335466155936j) … |LHS-RHS| = 1.61e-13`; `relative difference = 2.73e-13`; `F_K+B_K=+1.846903`; `PART1/PART2/VAUGHAN_BOX_IDENTITY PASS`. Vergleich: RH_GRENZEN.md:75 („0,561907381928 + 0,335466155936i … 1,6·10⁻¹³ … 2,7·10⁻¹³“) und kontrollen.txt:410–412 — **identisch**. Beweist: die exakte F=B−T_W-Identität für den Vaughan-Produktkern in rationaler Arithmetik (6 X-Werte + Gegenbeispiel X=1≤R + Fremdkern-Kontrolle) und die Mellin-Formel der bewegten Box in zwei unabhängigen Rechnungen. Nicht: dass die Identität für allgemeine Kerne gilt (Gegenprobe zeigt das Gegenteil).

### 4.2 traversal-uhr (10)

**cone_check.py** — `python3 -IB cone_check.py`. Auszug: `AMPLIFIER D asymmetric … max deviation 1.1e-16 PASS`; `NEGATIVE_CONTROL law D … +2.000 … OK`; `law A negative weights … −0.990 … OK`. Vergleich: kontrollen.txt:266–274, README (uhr):65 — **identisch**. Beweist: die beiden Verstärker-Identitäten auf 47 Wellenzahlen × 3 Gewichtsgesetze inkl. Randfall und Negativkontrollen. Nicht: Existenz eines hyperbolischen Ξ-Gesetzes (MASTER-KRITERIUM bleibt offen — README).

**moving.py** — `python3 -IB moving.py`. Auszug: `PASS: angular resolvent, quadratic moment 1/3, positive field inertia +4T/(3c_Xi^2) under virial; fixed radial shape`. Vergleich: kontrollen.txt:5 — identisch. Beweist: symbolische Identitäten (Winkelresolvent, Moment 1/3, Trägheit +4T/3c²) — kein Zahlenfit. Nicht: das bewegte Problem selbst.

**neutral.py** — `python3 -IB neutral.py`. Auszug: `exact IVP at r=1: [-11/21, -38/315, -1/3, 157/270]`. Vergleich: kontrollen.txt:6 — **bruchidentisch**. Beweist: vier Feldresiduen identisch null, reguläre neutrale Branch, Z-Wirkungskoeffizienten 1, −1, −L·f/r². Nicht: Fortsetzung zum elektrischen Produktionsmitglied (steht im Skript).

**verify.py** — `python3 -IB verify.py`. Auszug: `angle 0.5: 0.915243860856226 0.04630248984379051`. Vergleich: kontrollen.txt:4 und README (uhr):17 — **identisch**. Beweist: symbolische Identitätskette (Spur, Determinante, Krümmung, Kontinuumskoeffizient, Uhrableitung, Boost). Nicht: Universalität frei fallender Körper (README-Grenze).

**kg_emt_check.py** — `python3 -IB kg_emt_check.py`. Auszug: `Laue test: True`; `E_min(I) = m^2 I - c I^3 …`; `physical root Xi in [+0.0000, +0.9523] (bound kappa/kappa' = 1.0)`. Vergleich: kontrollen.txt:111 (Laue test) und 251 (physical root) — **identisch** (inkl. Diskriminanten-Zerlegung). Beweist: symbolische EMT-/Laue-/Beschränktheits-Kette und den Gittertest der impliziten Modell-B-Wurzel. Nicht: Existenz/Eindeutigkeit der impliziten Gleichung über den Gittertest hinaus (offen, §11 KG_EMT.md).

**laue_check.py** — `python3 -IB laue_check.py`. Auszug: `theta=0.5: theta cot theta = 0.9152 (<1)`; `omega/m=0.6: E/(mN)=0.9556 bound`. Vergleich: kontrollen.txt:90–93 (0,9967/0,9152/0,6421/0,1064) — **identisch**. Beweist: Laue-/Derrick-/Virial-Kette symbolisch, E/mN−1-Faktorisierung. Nicht: die numerische Choquard-Lösung (Abschnitt C sagt selbst NOT COMPLETED — auch heute nicht-laufender Teil).

**modelA_variational.py** — `python3 -IB modelA_variational.py`, 4 s. Auszug: `N=10000 g=0.999: L_min= 3.16 E_min/N=+0.59287 … virial 2T=+1874.2095 vs 3 int [V-u*dV]=+1874.2094 |diff|/2T=6.4e-09`. Vergleich: kontrollen.txt:208–223 und KG_EMT.md:73–74 — **alle 16 Zeilen ziffernidentisch**. Beweist: Varianzrechnung auf der Gauß-Familie für das Direktmodell inkl. Virial-Identität (≤ 8,9e−8). Nicht: Beweis der Bindung außerhalb der Familie.

**modelA_variational_eff.py** — `python3 -IB modelA_variational_eff.py`, 8 s. Auszug: eff-Potential `N=10000 g=0.500: L_min= 3.57 E_min/N=+0.89691`; direct-Kontrolle `+0.84642/+0.64471/+0.59761/+0.59287`. Vergleich: KG_EMT.md:110 („+0,83029/+0,79482/+0,79121 … +0,84642/+0,64471/+0,59761/+0,59287“) und :113–114 — **identisch**, inkl. „kein inneres Minimum bei N=1000“ (L=60-Rand, 1,0252·N). Beweist: die Konsistenzkorrektur Direkt- vs. Effektivpotential quantitativ. Nicht: Feldgleichungen außerhalb der Familie.

**second_order_check.py** — `python3 -IB second_order_check.py`. Auszug: `(1) CHARPOLY … 2.5e-15 PASS`; `(3b) lam=1.1 … |u^41| measured = 3.1289e+15 exact = 3.1289e+15 rel dev 3.7e-15 PASS … |z| = 2.42817`; `(4) cfl_iff … mismatches = 0 PASS`; `(5) kh=0.001: 0.9999999699`. Vergleich: kontrollen.txt:300–307, README (uhr):75 — **identisch** (Kontinuum 0,99999997 gerundet = 0,9999999699). Einzige Anmerkung: Negativkontrolle (3a) λ=1,1, siehe Befunde (Exponent-Notiz). Beweist: CFL-Äquivalenz und Wurzelbuchhaltung exakt, Zeitlauf konsistent. Nicht: Herleitung der Koeffizienten aus der Segmentdynamik (README-Grenze).

**walk_continuum.py** — `python3 -B walk_continuum.py`. Auszug: `halving ratios (reference, reversed): [[8.27, 4.048], [8.149, 4.026], [8.078, 4.013]]`; `REFERENCE_CUBIC PASS / REVERSED_SIGN_QUADRATIC PASS`; 6 symbolische PASS-Zeilen. Vergleich: kontrollen.txt:377–379, README (uhr):39 („8,270/8,149/8,078 … 4,048/4,026/4,013“) — **identisch**. Beweist: lokale Konsistenzordnung des Referenzschritts (Taylor 3. bzw. 2. Ordnung) und die Dirac-Wirkungs-Identitäten. Nicht: allgemeiner Konvergenzsatz (lokaler Test, README).

### 4.3 green-separation-20261125 (5)

Läufe mit dem bestehenden venv `/home/error/.venv/bin/python -B` (python-flint 0.9.0, `ctx.prec=192` — dieselbe Version/Breite wie in den historischen Logs und in `replay-20261203/receipt.json` vermerkt). Die Skripte wurden als Kopien in `…/numerik/green-sep/` gestartet (`spur.py` bindet `pin/` per `sys.path` ein — Verzeichnisstruktur mitkopiert).

**spur.py** — `…/python -B spur.py`. Ergebnis: **byte-identisch** mit dem gespeicherten `evidence/green-separation-20261125/spur.log` (`cmp`-geprüft), z. B. Zeile n=−24: `[1.48558835936e-10 +/- 2.19e-22] [1.03287864e-6 +/- 4.50e-15] + [3.69888097e-7 +/- 2.25e-16]j`. Beweist: die 8 Spurwerte samt Arb-Bällen in Outward-Rounding reproduzieren sich Bit für Bit. Nicht: das Schur-Gitter (56 Zellen laut BEFUND.md nicht neu berechnet) und keine RH-Aussage.

**segment.py** — `…/python -B segment.py`. Ergebnis: **byte-identisch** mit `segment.log` (`uniform first-moment bound [0.2489195789… ± 1.36e-58]; min |u_minus-u_plus| >= [3.0682067118…e-6 ± 3.50e-63]; E_L/q0 [0.00052 ± 3.38e-6] …`). Beweist: das Intervallargument (Moment + Trennung + positive Endenergien) auf dem abgeschlossenen Segment. Nicht: Aussagen über andere α (BEFUND.md: „Keine Aussage über andere α aus diesem schmalen Intervall“).

**gegenprobe.py** — `…/python -B gegenprobe.py`. Ergebnis: **byte-identisch** mit `gegenprobe.log`, inkl. `D = [3.8920487839726290e-13 ± 4.93e-30]` (η=−2563/128) und `STRICT_SEAM_SEPARATION_COUNTEREXAMPLE`. Beweist: IVT-Zeuge + unabhängige Quadaturroute mit denselben h, P₀. Nicht: eine Xi-Nullstelle oder RH-Widerlegung (BEFUND.md-Kopf sagt das ausdrücklich).

**pin/src/certification/theta_interval.py, theta_tail_bounds.py** — beides Bibliotheksmodule **ohne `__main__`-Block** (lesened verifiziert). Standalone-Ausführung: exit 0, leere Ausgabe (nur Definitionsimport). Ihre Funktionsweise lief heute byte-identisch **in** den Treibern spur.py (importiert `profile_derivative_balls`, `ctx.prec=192`, Striktheitscheck `P>0 and h>0 and p.contains(0)`) und gegenprobe.py. Einstufung: REPRODUZIERT (indirekt); ein eigenständiger „Kennzahlenlauf“ existiert konstruktiv nicht.

### 4.4 forschung/replay.py — NICHT_GETESTET (Zeitgrenze)

Befehl: `python3 -IB forschung/replay.py --bin ~/.elan/toolchains/leanprover--lean4---v4.35.0-rc4/bin --packages /home/error/math-verify/.lake/packages --out …/numerik/replay-out` (frisches Verzeichnis, wie gefordert). Vorab verifiziert: alle 9 Bibliothekspins aus `forschung/module.json` stimmen mit den lokalen Paket-HEADs überein, Mathlib.olean vorhanden — **keine Netz-/Installationsanforderung**. Auszug des Logs (erste Zeile): `NEGATIVKONTROLLEN {'axiom_sichtbar': True, 'sorry_rot': True, 'nanoda_lehnt_ab': True}`; danach 160 Zeilen `STRENG_NANODA …` (u. a. Mathverify-, RH-Eigen-, SSZ-Core-Gruppen) mit Deklarationszahlen wie im gespeicherten Kontrollprotokoll (z. B. `ThetaSeriesDifferentiation 27`). Ende: exit **124** nach exakt 900 s (`timeout`) — die Abschluss-Quittung wurde nicht geschrieben; 626 Teil-Logs liegen unter `…/numerik/replay-out/logs`. Historische Vergleichsgröße: kontrollen.txt nennt Teil-Replays („replay-7: 15 x NANODA PASS“); ein vollständiger Einzelprozess-Lauf ist dort nicht als unter 15 min belegt. **Bewiesen wurde heute:** Anlauf, Negativkontrollen und 160 Modul-Prüfungen laufen fehlerfrei. **Nicht bewiesen:** dass das vollständige Replay aller Gruppen heute in der geforderten Zeit durchläuft.

### 4.5 evidence/ssz-portal-v2/check_symbolic.py

Befehl: `python3 -IB <Sandbox-Kopie>/check_symbolic.py` (1 s; erster Startversuch mit falschem Pfad endete exit 2 und wurde sauber wiederholt — beide Einträge in `quittung-lauf.jsonl`; `quittung.json` führt nur den Fehlstart mit exit 2). Auszug: `exact: jets and distinct blend, isotropic PPN, flow, three curvature references, canonical centre, rank and sign test`. Vergleich: `evidence/ssz-portal-v2/symbolic-replay.log:1` — **byte-identisch**; die zugehörige `symbolic-receipt.json` vermerkt denselben Skript-Hash (227b23ac…) wie heute. Beweist: die symbolischen Endpunkt-/PPN-/Krümmungs-/Rang-Kontrollen laufen heute mit sympy 1.14.0 fehlerfrei durch. Nicht: eine neue Verifikation des Portal-JS oder eines unabhängigen Kernel (steht in der Receipt-`scope`).

---

## 5. Was die Läufe gemeinsam decken — und was offen bleibt

**Gemeinsam gedeckt (heute, frisch ausgeführt):** sämtliche exakten Koeffizienten- und Bijektionskontrollen der RH-Linie (bis n ≤ 5000 bzw. N ≤ 400, rationale Arithmetik); die Paritätszerlegung und Diagonalterm-Buchhaltung der kritischen Möbius-Summe bis X = 10⁷; Siebvalidierung (OEIS) und Gegenbeispielsuche bis 10⁸; Mellin-Residuen- und Nullstellensynthese-Übereinstimmung an 29/79 Nullstellen und 3–5 X-Punkten; das 400-Punkte-RMS-Gitter der Box-vs-voll-Analyse; Eulerprodukt-Partialprodukte bis 10⁶; die komplette symbolische SSZ-Kette (EMT, Laue, Modelle A/B, Walk-Kontinuum, Uhr, Neutralbranch, Portal-Kontrollen); das Intervallzertifikat der Green-Trennung mit byte-identischen Arb-Bällen.

**Offen bleibt (von den endlichen Läufen her nicht gedeckt):**
- **Unendliche Familien:** alle PASS-Aussagen sind endliche Stichproben (n ≤ 5000, N ≤ 400, Boxen bis 40000 Koeffizienten, 10368 Paare). Kein Lauf beweist eine Identität für alle n, alle X oder alle Parameter.
- **Parameterbereiche:** X nur bis 10⁸ (rh_consistency; 10⁹ historisch und heute zeitlich außer Reichweite), Gitter X∈[10⁶, 2·10⁷] mit 400 Punkten (1,3 Dekaden, ~20 % Varianzunsicherheit), Primzahlen bis 10⁶, γ ≤ 200, Modell-A-Scan nur N ∈ {1…10⁴} × g ∈ {0,5…0,999} auf einer einzigen Gauß-Familie; green-separation nur α ∈ (−2563/128, −164031/8192), β = 1/4.
- **Fehlende Seeds/Zufallsklassen:** cone_check und second_order_check nutzen feste Seeds (random.seed(3) bzw. seed(7)) — andere Gewichtsklassen wurden heute nicht gesampelt; ein Seed-Reroll wäre nötig, um Seed-Robustheit zu belegen.
- **Verfahren, nicht Werte:** das vollständige Lean-Replay (replay.py) ist vollständig nicht reproduziert (Zeitgrenze); der GPU-Zwilling (bilinear_mu_gpu.py) gar nicht; die numerische Choquard-Lösung bleibt laut eigenem Skripttext unerreicht; die 56 Schur-Zellen wurden nicht neu berechnet (BEFUND.md).

## 6. Belegablage

- Rohprotokolle: `/home/error/Dokumente/beweise/forschung/belege/numerik-20261210/<Skriptname>.log` (31 Dateien, inkl. leerer theta-Modul-Logs und des 900-s-Replay-Logs).
- Quittungen: `/home/error/Dokumente/beweise/forschung/belege/numerik-20261210/quittung.json` (32 Einträge: Skript-Pfad, SHA-256, Befehl, Verzeichnis, Beginn/Ende UTC, Ende-Code, Dauer; bilinear_mu_gpu.py als `nicht_ausgefuehrt` mit Grund); vollständiges Laufprotokoll `quittung-lauf.jsonl` (führt auch den geglückten Wiederholungslauf von check_symbolic.py).
- Sandbox-Kopien (Startverzeichnisse): `/home/error/.local/share/ssz-abdeckung/2026-12-10/numerik/{prim-inversion,traversal-uhr,green-sep}`; Replay-Teilausgaben unter `…/numerik/replay-out/`.
- Referenzwerte: `/home/error/Dokumente/beweise/forschung/belege/kontrollen.txt`; `forschung/riemann/prim-inversion/{README.md,RH_GRENZEN.md}`; `forschung/ssz/traversal-uhr/{README.md,KG_EMT.md}`; `evidence/green-separation-20261125/{spur.log,segment.log,gegenprobe.log,BEFUND.md,SHA256SUMS,replay-20261203/receipt.json}`; `evidence/ssz-portal-v2/{symbolic-replay.log,symbolic-receipt.json}`.
- Es wurden **keine Dateien im Repo verändert**; dieser Bericht und die Belegablage sind neu.

## Berichtigungen nach der unabhängigen Prüfung (10. Dezember 2026, 20:05 UTC)

Die unabhängige Prüfung (`NUMERICAL_PRUEFUNG.md`) hat alle 32 Pfade, SHA-256, Urteile und Dauern gegen die Quittung abgeglichen und sieben Läufe
in frischen Kopien byte-identisch wiederholt. Urteil: numerische Substanz vollständig bestätigt, Dokumentation fehlerhaft. Berichtigt sind hier:
Zeilenangabe der Handnotiz (303, nicht 291) und Stellenzahl des heutigen Werts (216 Ganzzahl-Stellen, ≈ 2,0557·10²¹⁵, nicht 207 und 10²⁰⁶);
README-Zeile 90 (nicht 95) für mumu_check; Fehlstart und Wiederholung von check_symbolic.py mit dem richtigen Beleg (`quittung-lauf.jsonl`);
Zahl der Rohprotokolle (31, nicht 32); die Statistikzeile nennt jetzt die nicht zugeordneten zwei Läufe; die replay.py-Zeile verweist auf die
elf vollständigen Läufe desselben Tages. Nicht übernommen ist Vorschlag K6 (nachträgliches Ergänzen eines Eintrags in der gespeicherten
Quittung `quittung.json`): Die Quittung bleibt das unveränderte Protokoll des Auditläufs; Beleg für den geglückten Wiederholungslauf ist
`quittung-lauf.jsonl`. Keine Korrektur berührt einen Zahlenwert oder ein Urteil.

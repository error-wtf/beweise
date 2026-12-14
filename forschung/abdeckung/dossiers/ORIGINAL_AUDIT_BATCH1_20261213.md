# ORIGINAL_AUDIT_BATCH1 — 17 unauditierte Originalarbeiten (Carmen Casu / Lino Casu)

Stand: 2026-12-13. Auditor: Arbeitsagent (dieser Lauf). Auftrag: formale Abdeckungsprüfung der
noch nicht geprüften Originalarbeiten aus `forschung/abdeckung/ORIGINALPAPIER_REGISTER.json`.

Geprüfte Einheiten (17, = die 15 Auftrags-Einheiten + die im Register gefundenen weiteren
unauditierten D066 und D068): D035, D038, D040, D042, D044, D046, D047, D048, D052, D053,
D054, D055, D056, D064, D065, D066, D068.

Nicht erneut geprüft (berechtigte Voreinträge, Stand 2026-12-13): D033, D036, D037, D041, D043,
D045, D049.

## 0. Verfahren

1. **SHA-256-Verifikation**: alle 17 PDFs gegen `ORIGINALPAPIER_REGISTER.json` (`sha256sum` /
   Python `hashlib`). **Alle 17 stimmen überein, keine Abweichung.** Zusätzlich: die in
   `EINHEITEN.json` hinterlegten Hashesweiche weicht vom Register nicht ab (Cross-Check: keine
   Abweichung).
2. **Textextraktion**: `pdftotext -layout` aller 17 PDFs; alle 17 Papers vollständig gelesen
   (insgesamt 9805 Zeilen Extrakt).
3. **Grep-Abgleich** gegen den *gesamten* Lean-Bestand des Repos (2273 `.lean`-Dateien unter
   `forschung/`, `eigen/`, `quellen/`, `third-party/`), Index über
   `^(theorem|def|lemma|structure|abbrev|instance)` (27196 Zeilen, 27196 eindeutige Namen vor
   Dubletten-Kollaps). Zusätzlich direkte Sichtung der einschlägigen Module.

**Wichtiger Strukturbefund**: Der formale Gehalt dieser Paper wird überwiegend von Korpora
getragen, die **nicht** in den im Auftrag genannten Verzeichnissen liegen
(`SSZ-GM-Korrektur/korrektur` = M1-Analytik, `forschung/ssz/gesamtmanuskript` = M0). Die für
diese Charge maßgeblichen formaren Korpora sind:

| Korpus | Ort | Relevanz für diese Charge |
|---|---|---|
| CarmenCore | `forschung/ssz/carmen-core/CarmenCore/` (14 Module) | direkte Formalisierung der Segment-Formeln (clockRate N = 4/N, ξ, strukturelle Frequenz, Spiral-Identitäten, Langer-Transform analog, Sagnac) |
| SSZ-Verwandt | `eigen/ssz-verwandt/{uhren-frequenz,radiale-transformation,kosmologie}/` (4 Module) | Frequenz-Loop-NoGo, Rindler-Redshift-Counterexample, radiale Schrödinger-Transform, FLRW-Lapse-Äquivalenz |
| traversal-uhr | `forschung/ssz/traversal-uhr/` (SegmentationInertia, BandLimit, …) | Segmentations-ODE, Lorentz-Eindeutigkeit, Mass-Shell |
| Mathverify | `forschung/mathverify-korrektur/Mathverify/SszItem9Unterbestimmung.lean` | Ξ-ODE der SSZ-Gradientengleichung, `sol_p3_original_claim_is_false` |
| M0 gesamtmanuskript | `forschung/ssz/gesamtmanuskript/` (27 Module) | SSZSegmentationCore, SSZMetricReconstruction, SSZTensorNewtonV12, SSZInverseSagnac, … |

SHA-256 (16-Hex-Stellen) der zitierten Lean-Dateien: Clock `e575fda41eb7fb33`, Frequency
`bac9caf33104ee8b`, Traversal `614d69bfd4465ea2`, SpiralRelativity `e36f92bcb289f201`,
PhysicalLimits `4dc70d75ec203715`, FrequencyLoopNoGo `2bc6f84b97c2ce9e`,
RindlerFrequencyCounterexample `d1f4a3907a7b1311`, RadialSchrodingerTransform
`7fa3bd7b5730f467`, SegmentationInertia `f3df1cbcd201c2d0`, SszItem9Unterbestimmung
`9d2e1a13b060df2c`, SSZMetricReconstruction `051d3090668b9989`, SSZTensorNewtonV12
`855e1e2e811142ac`, SSZDiamondFeedback `e450ba07f1c076f6`, SSZWalkDynamics `05b15d9a3147e90e`,
SSZSegmentationCore `07eb12956b540ef7`, SSZInverseSagnac `7ff2f2787f6a9a19`.

## 1. Übersichtstabelle

| Einheit | Titel (Register) | Seiten | Aussagen | formalisiert | teilw. | nicht | N/A | Flags |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| D035 | A New Perspective on Light, Gravity and Black Holes | 11 | 7 | 2 | 2 | 1 | 2 | 1 |
| D038 | Radial Scaling Gauge in QM: Coulomb, Langer, Geometric Phase | 12 | 6 | 3 | 1 | 2 | 0 | 0 |
| D040 | Radial Scaling Gauge for Maxwell Fields | 11 | 7 | 0 | 5 | 2 | 0 | 0 |
| D042 | Infalling Matter and Radiowaves | 6 | 4 | 0 | 0 | 0 | 3 (+1 phys. fragw.) | 1 |
| D044 | Frequency-Based Framework for Gravity, Light, BHs | 34 | 11 | 3 | 4 | 1 | 2 | 2 |
| D046 | π and ϕ as Structural Constants | 9 | 8 | 0 | 1 | 0 | 3 | 5 |
| D047 | No-Go Theorem for In-Flight Photon Retuning | 6 | 4 | 1 | 2 | 0 | 1 | 0 |
| D048 | Natural Boundary of Black Holes / Cosmic Censorship | 24 | 9 | 0 | 1 | 1 | 5 | 3 |
| D052 | Segment-Based Group Velocity | 14 | 9 | 1 | 5 | 0 | 2 | 1 |
| D053 | Origin of Molecular Zones in Expanding Nebulae | 27 | 11 | 0 | 1 | 3 | 4 | 2 |
| D054 | Frequency-Based Curvature Detection | 11 | 5 | 1 | 0 | 2 | 1 | 1 |
| D055 | ϕ as a Temporal Growth Function | 4 | 4 | 1 | 1 | 0 | 2 | 0 |
| D056 | Interpretation of Gravitational Redshift | 4 | 5 | 0 | 1 | 1 | 3 | 0 (+1 Tippfehler) |
| D064 | Maxwell Waves as Rotating Space | 4 | 4 | 0 | 0 | 1 | 2 | 1 |
| D065 | Solution to the paradox of singularities | 11 | 6 | 2 | 2 | 1 | 2 | 0 |
| D066 | On the complete metric of Black Holes | 12 | 7 | 0 | 1 | 0 | 6 | 0 |
| D068 | Testing Curvature-Induced Spectral Mode Selection | 11 | 5 | 1 | 0 | 1 | 3 | 0 |
| **Summe** | | | **108** | **15** | **26** | **16** | **41** | **17** |

Klassifikationsschlüssel: (a) formalisiert = Lean-DeklarationSame-Stärke gefunden; (b) teilw. =
 nur Teil/Spezialfall/schwächere Folgerung/Definition/Notation; (c) nicht = kein Bezug (Grep
leer, s. §3); (d) N/A = expositorisch/physikalische Spekulation ohne präzise Mathematik.

## 2. Paper-spezifische Abschnitte

### D035 — Segmented Spacetime: A New Perspective on Light, Gravity and Black Holes (11 S.)

| # | Aussage (1 Zeile) | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | **2ϕ = π** | S. 1 | teilw. + FLAG | Lean beweist das *Gegenteil* als strenge Ungleichung: `CarmenCore.pi_lt_two_golden : Real.pi < 2*golden` (SpiralRelativity.lean:116), hergeleitet aus `pi_not_two_golden_under_bound` (:47) unter π<22/7. 2ϕ = 3.23607 ≠ π = 3.14159. |
| C2 | Segmentanzahl pro Periode N = 4·f; Basis N₀ = 4 | S. 2–3 | formalisiert | `CarmenCore.four_from_quarter` (Phase.lean:41), `phase_period` (:18), `Clock.reference_rate : clockRate 4 = 1` (Clock.lean:18), `reference_xi` (:19). |
| C3 | λ = 4c/N, r = λ/2 | S. 3 | teilw. | algebraisches Analogon: `Traversal.wavelength_input_reproduces_c_over_lambda` (Traversal.lean:40), `countFromWavelength` (:33). |
| C4 | Log-Spirale r(θ)=r₀e^{kθ}, k=2ln(φ)/π; Radius ×φ pro Viertelumdrehung | S. 6–7 | formalisiert | `SpiralRelativity.spiral_quarter : spiral R (θ+π/2) = golden*spiral R θ` (:18), `spiral_full_turn` (golden^4, :26), `spiral_log_index` (:120), `Phase.growth_step` (:84). |
| C5 | Anhang-Skript: Endsegmentierung S_end = 4·φ^{log_φ(10⁶)} = 4 000 000 bei r_end=1, r_start=10⁻⁶ | S. 11 | nicht | numerisch verifiziert (4·φ^28.7098… = 4 000 000 exakt — Identität φ^{log_φ x}=x, kein Theoremgehalt). Grep nach 4000000/4e6-Segmentierungstheorem: leer. |
| C6 | Licht im schwarzen Loch zu λ≈300 m / 1 MHz komprimiert; beim Austritt λ≈1.2 km, f≈250 kHz | S. 8–9 | N/A | physikalische Spekulation; die Zahlen sind intern konsistent (c/299.79 m = 1 MHz; c/1199.17 m = 250 kHz), aber ohne formale Mathematik. |
| C7 | Gravitation verlangsamt Licht nicht, komprimiert nur Wellenlänge | S. 8 | N/A |物理 Postulat. |

**Flag D035-F1**: C1 (2ϕ=π) ist falsch; der formale Bestand weist π < 2ϕ strikt nach.

### D038 — Radial Scaling Gauge in QM: Coulomb, Langer, Geometric Phase (12 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | Radiale Schrödinger-Gleichung mit l(l+1)-Barriere | §A.1, S. 10 | formalisiert | `RadialTransform.reducedResidual` (RadialSchrodingerTransform.lean, def) + `radial_chain` (:22). |
| C2 | Logarithmische Radialskala r = exp(x), Halbebene → ℝ | §A.2 | formalisiert | `RadialTransform.changeRadial a w x := exp(a·x)*w(exp x)` (def), `radial_chain` (:22). |
| C3 | **Langer-Korrektur l(l+1) → (l+1/2)²** entsteht aus der Transformation | §5, §A.2 | formalisiert | `RadialTransform.langer_residual` (:49) — exakt diese Substitution unter `changeRadial (-1/2)`; `naive_residual_gap : k·l(l+1)y − k(l+1/2)²y = −(ky)/4` (:80). |
| C4 | WKB-Quantisierung des Coulomb-Potentials reproduziert Bohrsches Spektrum E_n = −mκ²/(2ℏ²n²) | §6 | nicht | Grep `WKB`, `Bohr`, `Coulomb` (als Deklaration): leer (M1T06 nennt "Coulomb-Term" nur im Kommentar). |
| C5 | Tortoise-Koordinate r* = r + 2M ln|r/2M−1| als Analogie | §4 | nicht | keine Deklaration; expositorisch. |
| C6 | "28/28 parameter-free RSG validation tests" | §8 | nicht | numerischer Behauptungsbestand, kein Lean-Bezug. |

Keine Flags: alle Standard-QM-Aussagen sind korrekt (Langer-Substitution, Bohrspektrum).

### D040 — Radial Scaling Gauge for Maxwell Fields (11 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | dρ = s(r)dr; k_eff = k·s(r); ω = ck invariant | §2–3 | teilw. | `Traversal.opticalFactor` (:47), `radialTimePerLength` (:48), `radial_time_factor` (:50). |
| C2 | Transformierte radiale Wellengleichung (1/s)∂_r((1/s)∂_r E) − (1/c²)∂²_tE = 0 | §4 | nicht | keine PDE-Deklaration (grep: radial scaling wave eq leer). |
| C3 | Laufzeit t = (1/c)∫s dr; Δt = (1/c)∫(s−1)dr = (1/c)∫Ξ dr | Anhang A.1 | teilw. | `Traversal.finite_path_time` (:81) (endliche Additivität), Additivität der Phase `phase_increment_additive` (:76). |
| C4 | Linsung α ≈ ∫∇⊥ ln s dl | Anhang A.2 | nicht | keine Deklaration. |
| C5 | Sagnac Δt ≈ 4ΩA/c²; ΔΦ = ωΔt; Kreis Δt = 4ΩπR²/c² | Anhang C | teilw. | `CarmenCore.Sagnac.sagnac_difference : plusTime−minusTime = 2Tb/(1−b²)` (Sagnac.lean:24), `sagnac_sum` (:15), `geometric_remainder` (:52), `geometric_series_limit_error` (:60); bereits auditierte Familie D033. |
| C6 | Abschlussbedingung t± = L/(c∓v), Δt = 2Lv/(c²−v²) ≈ 4ΩA/c² | Anhang C | teilw. | algebraisch: mit v=ΩR, L=2πR ergibt 2Lv/(c²−v²) in leading order 4ΩA/c²; exakte Form nicht formalisiert; verwandt `Sagnac.sagnac_direction_reversal` (:41). |
| C7 | Einbettung D(r) = √(−g_tt); D = D_SSZ | Anhang | teilw. | `SSZMetricReconstruction.clock_factorization` (SSZMetricReconstruction.lean:91): A=1/(1+Ξ_Out), γ=1+Ξ_In ⟹ A/γ = 1/((1+Ξ_Out)(1+Ξ_In)). |

### D042 — Infalling Matter and Radiowaves (6 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | **v_total = v_fall + v_eigen** (galileische Addition) | §3, §5 | N/A + FLAG | widerspricht der im Bestand formalisierten relativen Geschwindiggsaddition: `PhysicalLimits.velocity_add_regular` (PhysicalLimits.lean:37, |u|,|v|<1). Grep `vfall`/`v_fall`/`infall`/`accretion`: leer. |
| C2 | Birkhoffs Satz erzinge endlichen Radius r>0 | §4 | N/A | physikalische Fehlanwendung (Birkhoff gilt für Vakuum-lösungen); keine formale Mathematik. |
| C3 | Radiowellen-Vorläufer als Vorboten der Ejektion | §5–6 | N/A | observationelle Spekulation. |
| C4 | Energeerhaltung segment-relativ | §6 | N/A | Konzept. |

**Flag D042-F1**: C1 (galileische Addition) ist mit dem formalisierten Korpus inkonsistent.

### D044 — Frequency-Based Framework for Gravity, Light and Black Holes (34 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | f_obs = f_emitt·N_emitt/N_obs; reziproke Beobachtung "beide können Recht haben" | §5, §6.1 | formalisiert + FLAG | `Frequency.clock_frequency_ratio` (Frequency.lean:12), `stationary_signal_ratio` (:17); **aber** `Frequency.inverse_ratios_conflict` (:22): N/M = M/N ⟹ N = M — die reziproke Symmetrie, die das Paper behauptet, ist formal als unmöglich bewiesen. |
| C2 | E = h·f·(N/N₀) | divers | formalisiert | `Clock.structuralFrequency f0 N := f0*N/4` (:59), `structural_clock_product : structuralFrequency·coordinateClockFrequency = f0²` (:69), `Traversal.traversal_energy : h*traversal·N/L = h*f` (Traversal.lean:24). |
| C3 | N(v,φ) = N₀·γ(v)·k(φ) | §4.1 | teilw. | `SpiralRelativity.segmentation_product_clock : clockRate(4·lorentz β·k) = √(1−β²)/k` (:82). |
| C4 | t ∝ log_φ(R)·θ | §4.1.1 | teilw. | `SpiralRelativity.spiral_log_index` (:120). |
| C5 | Unschärferelation "bleibt gültig, ist aber irrelevant" | §6.2 | N/A | Konzept. |
| C6 | **π = 2ϕ** am Horizont; Grover-Punkte r=(4/π)√N | §9 | FLAG | s. D035-F1; `pi_lt_two_golden` beweist π < 2ϕ strikt. Grover-Analogie: N/A. |
| C7 | E = mc² als Sonderfall; m_segment = (1/2c²)·N·s² | §11.1–11.2 | teilw. | `PhysicalLimits.elasticEnergy K N s := K·N·s²/2` (:71), `elastic_energy_scale` (:73), `elastic_mass_calibration_free` (:78, Negativkontrolle). |
| C8 | λ = 4c/N, f = c/λ = N/4, E = h·N/4 | §9.2, §11.2.3 | formalisiert | `Clock.clockRate N := 4/N` (:13), `structural_frequency_increases` (:63). |
| C9 | Feld N(t_x,t_y) = Σᵢ|fᵢ|², fᵢ = sin(2π/λᵢ(t_x cos θᵢ + t_y sin θᵢ)+ϕᵢ) | §10 | nicht | quasiperiodisches Feld = Domain von D036 (bereits auditiert); hier keine eigene Deklaration. |
| C10 | GR-Vergleichskurve f_GR(r) = f_∞·√(1−r_s/r) | §11 | teilw. | `RindlerFrequencyCounterexample.redshift_nontrivial` (RindlerFrequencyCounterexample.lean:14) als Lapse-Ratio-Struktur; exakte Schwarzschild-Formel nicht formalisiert. |
| C11 | "It may not meow, but when it comes to AI it can talk" | §4.1.2, Anhang | N/A | expositorisch. |

**Flags D044-F1** (2ϕ=π, s.o.), **D044-F2** (Reziprokosität vs. `inverse_ratios_conflict`).

### D046 — π and ϕ as Structural Constants (9 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | π_Spiral = √(1+k²)/k (Bogenlength-Definition von π entlang der Log-Spirale) | S. 3 | teilw. | die Bogenlängen-Ableitung ds = r√(1+k²)dθ ist korrekt für k≠0; die *Definition* π_Spiral = √(1+k²)/k ist nicht formalisiert. |
| C2 | k→0: π_Spiral → ∞, "in Euclidean space k=0 and classical expect π" | S. 3–4 | FLAG | der paper-Eigene Grenzwert ist 0/0; der Text behauptet beides (∞ und π). Intern inkonsistent. |
| C3 | **2ϕ = π**; π = 1/2 (Frequenz-Konvention) | S. 1, 4 | FLAG | s. D035-F1; 2ϕ=3.236≠π; "π=1/2" ist eine Einheiten-Konvention, keine Eigenschaft von π. |
| C4 | r = r₀e^{−λN}; "Für N→∞ bekommen wir r→1" | S. 4–5 | FLAG | für λ>0 gilt e^{−λN}→0, also r→0, nicht r→1. Falsch außer r₀=1 ∧ λ=0. |
| C5 | π_eff = 4ϕe^{−λN} → 3.141… | S. 5 | FLAG | für λ>0, N→∞ gilt π_eff → 0, nicht → 3.14159. |
| C6 | N_max ≈ 42 aus log(s₀)/log(φ) ≤ …; "the ultimate answer to life" | S. 7–8 | FLAG (Numerologie) | die Formel ist trivial (Umstellung von s_φ(N)≤l_p); der Wert 42 wird durch Wahl von s₀ erzeugt; das Paper räumt Selbst Ironie ein. Grep `42` als N_max im Lean-Bestand: leer. |
| C7 | l_p = √(ħG/c³) | S. 8 | N/A | Standardformel, korrekt; expositorisch. |
| C8 | "topologically only radius 1 leads to π=2ϕ" | S. 1 | FLAG | s. C3/D035-F1. |

**Flags: 5** (C2, C3, C4, C5, C6; C8 zählt mit C3).

### D047 — No-Go Theorem for In-Flight Photon Retuning (6 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | **No-Go**: wenn ν_photon ∝ ν_atom entlang des Weges, dann z = 0 (kein messbarer Shift) | Kernpaper | formalisiert | `Frequency.locked_signal_no_shift : (f*D1)/D1 = (f*D2)/D2` (Frequency.lean:29) — exakt die No-Go-Algebra. |
| C2 | GR-Standardform: E∞ = −k_μξ^μ konstant; ν(r) = −k_μu^μ; ν_B/ν_A = √(−g_tt(A))/√(−g_tt(B)) | S. 3 | teilw. | keine Killing-Vektor-Deklaration; Analogon: `RindlerFrequencyCounterexample.redshift_nontrivial : 0 < lapse(x)/lapse(y) < 1` für x<y (Rindler-Frequenz-Counterexample-Modul). |
| C3 | ν_B/ν_A = D_SSZ(A)/D_SSZ(B) = (1+Ξ(B))/(1+Ξ(A)); D_SSZ = 1/(1+Ξ) | S. 5 | teilw. | `Clock.xi N := segmentFactor N − 1` (Clock.lean:14), `Frequency.stationary_redshift : 1/clockRate N − 1 = xi N` (:32); Produkt-Form `SSZMetricReconstruction.clock_factorization` (:91). |
| C4 | "Photon ist kein lokal getakteter Oszillator" | Schluss | N/A | Interpretation. |

### D048 — Natural Boundary of Black Holes / Cosmic Censorship (24 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | **2ϕ = π** | S. 1, 5 | FLAG | s. D035-F1. |
| C2 | π = 5·arccos(ϕ/2) | S. 7 | nicht (wahr) | numerisch verifiziert: arccos(ϕ/2) = arccos(0.809…) = π/5 exakt (d.h. cos(π/5)=ϕ/2, Standard-Identität). Grep nach cos(π/5)/golden-Identität im Lean-Bestand: leer. |
| C3 | r₊ = GM/c² für extremales Kerr (a=1) | S. 12 | N/A | korrekt (geometrische Einheiten); expositorisch. |
| C4 | Normalisierung G=M=r=c=J=a=1 | S. 13–16 | N/A | triviale Einheitenwahl. |
| C5 | r(θ) = e^{(ϕ/2π)θ}; Faktor e^{ϕ/4} pro Viertelumdrehung; **"r(π) = e^{(ϕ/2π)·2π} = 1"** | S. 17 | teilw. + FLAG | der Viertelumdrehungs-Faktor e^{ϕ/4} ist korrekt (e^{(ϕ/2π)(π/2)}=e^{ϕ/4}); aber die behauptete Startbedingung r(π)=1 ist nach der eigenen Formel falsch: e^{(ϕ/2π)·2π} = e^ϕ ≈ 5.043 (oder e^{ϕ/2}≈2.246, falls θ=π/2 gemeint ist) — nie 1. |
| C6 | Φ(θ) = +GM/r(θ) (Vorzeichenwechsel zum klassischen −GM/r) | S. 18 | N/A |getModeling-Entscheidung, im Text expliziert. |
| C7 | stufenweises Potentialwachstum e^{(ϕ/4)n} | S. 18–19 | N/A | folgt aus C5. |
| C8 | minimale Segmentierung 4ϕ am Horizont stützt Cosmic Censorship | S. 19–23 | N/A | Konzept. |
| C9 | **P = 4ϕ = 2π** (Umfang des Einheitskreises) | S. 13–14 | FLAG | 4ϕ = 6.472 ≠ 2π = 6.283. Falsch (gleiche Wurzel wie D035-F1). |

**Flags: 3** (C1, C5, C9).

### D052 — Segment-Based Group Velocity (14 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | v_group = L_seg·f/N | §2 | formalisiert | `Traversal.traversal L f N := L*f/N` (Traversal.lean:12), `traversal_per_cycle` (:19). |
| C2 | N′ = N₀·λ/λ′; f′ = f·N₀/N′; "exact match" der 21-cm-Linie | §3 | formalisiert (Algebra) + FLAG | `Traversal.countFromWavelength` (:33), `wavelength_substitution` (:34), `wavelength_input_reproduces_c_over_lambda` (:40). **Flag**: das "exakte Match" ist (i) numerisch nicht exakt (f′=1.4257×10⁹ Hz vs. echte 21-cm-Linie 1.4204×10⁹ Hz, 0.37 % daneben) und (ii) zirkulär (N₀=4 und N′ werden so gewählt, dass die Gleichung ausgefüllt wird — die Lean-Sätze zeigen, dass es eine Identität, keine Vorhersage ist). |
| C3 | Δf/f = GM/(c²R) ≈ 6.96×10⁻¹⁰ (Eerde) | §5 | teilw. | numerisch verifiziert (6.9608×10⁻¹⁰ ✓); Analogon `Frequency.stationary_redshift` (ratio−1 = ξ). |
| C4 | N_Observer = N₀·f_vac/f_Earth = 4.00000000280 | §5 | teilw. | verifiziert ✓; Analogon `Frequency.clock_frequency_ratio`. |
| C5 | S2: f/f′ = 1.0257470026244293; N′ = 4.102988010497717; N_S2 ≈ 0.103 | §6 | teilw. | Arithmetik verifiziert ✓; Interpretation "Segmentdichte nahe Sgr A*" spekulativ. |
| C6 | E = h·f′·(N′/N₀) = 9.1701×10⁻²⁰ J | §6 | teilw. | verifiziert ✓; Analogon `Traversal.traversal_energy`. |
| C7 | h_eff = h·N′/N₀ | §7 | teilw. | `PhysicalLimits.frequency_ratio_has_scale_freedom` (:81). |
| C8 | E = mc² als Sonderfall; Masse emergent | §9, Schluss | N/A | Konzept; verwandte Negativevaluierung `elastic_mass_calibration_free`. |
| C9 | N′_total = N′_location + N′_accelerated | §8 | N/A | additive Dekomposition (Domain von D045, bereits auditiert). |

**Flag D052-F1**: C2 ("exact match", zirkulär).

### D053 — Origin of Molecular Zones in Expanding Nebulae (27 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | zusammengesetzte Metrik g_μν = γ_seg²·g⁽¹⁾_μν für r≤r_seg (Gl. 4) | §4.4 | nicht | grep `gammaSeg`/`γ_seg`/`segmentDensity`: leer. |
| C2 | γ_seg(r) = 1 − α·e^{−(r/r_c)²}, α≈0.12, r_c≈1.9 pc (Gl. 10) | §5.2 | nicht | Fitbehauptung, keine Formalisierung. |
| C3 | T(r) = T₀/γ_seg (Gl. 9) bzw. T_obs = T_local/γ_seg (Gl. 15) | §5.2, §5.6 | nicht | das Paper selbst nennt den interpretativen Zusammenhang offen (§5.2 "Empirical important note"). |
| C4 | **Δv/v₀ ≅ γ_seg⁻¹ − 1 ≈ 0.1** | Gl. 12, 20 | FLAG | internal inkonsistent: mit γ≈0.9 ist γ⁻¹−1 = 1/9 ≈ 0.111; Δv≈5 km/s erzwingt v₀≈45 km/s, widerspricht aber dem eigenen Beobachtungswert 14–16 km/s (§2.4, §5.1). Figur 4 (γ≈0.88)Similarly. |
| C5 | **M_core = (c²/G)∫γ_seg dr ≈ (8.7±1.5) M⊙** (Gl. 14a/b) | §5.5 | FLAG | dimensionsanalyse: (c²/G)·γ·(4.5 pc) ≈ 9.4×10¹³ M⊙ — das Paper behauptet 8.7 M⊙, d.h. ~13 Größenordnungen Diskrepanz ohne Additional-Normierung. |
| C6 | ν′ = ν·γ_seg → ~1 GHz Shift in den cm-Bereich | §5.4 | nicht | 6-cm-Kontinuum = 5 GHz; γ=0.92 ⟹ 4.6 GHz (Shift 0.4 GHz, nicht 1 GHz); keine Formalisierung. |
| C7 | kT_local < E_bind (Gl. 13) | §5.4 | N/A | physikalisches Kriterium. |
| C8 | gebrochene Reziprozität zwischen g⁽¹⁾/g⁽²⁾ | §4.2 | teilw. | Analogon: `RelativePhase.reversible_segment_invariant` (:76), `directed_reciprocity_iff` (:82). |
| C9 | Segmentierung erzwingt Beschränktheit → kosmische Zensur | §8.2 | N/A | grep `censorship`: leer. |
| C10 | Hawking-Temperatur-Analogie | §5.7 | N/A | Konzept. |
| C11 | γ⁻¹−1 ~ 0.1 universal (η Car, AG Car, G79) | §7.2 | N/A | empirische Behauptung. |

**Flags: 2** (C4, C5).

### D054 — Frequency-Based Curvature Detection via Dynamic Comparisons (11 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | δ_AB = ln(ν_A/ν_B); Schleifenrest I_ABC = δ_AB+δ_BC+δ_CA = 0 in flachem Raum (Gl. 3/4) | §2, §4 | formalisiert | `Frequency.endpoint_log_triangle` (Frequency.lean:42), `endpoint_triangle_not_curvature_detector` (:49), `FrequencyLoopNoGo.open_chain` (:11), `closed_chain` (:21); `exact_edges_closed`/`closed_edges_exact`/`edge_residual_obstruction` (:62/:69/:80). |
| C2 | **"Krümmung kodiert in Schleifenresten"** (operationelle Krümmungsmetrie) | §4, §6 | FLAG | der formale Bestand goes weiter: `FrequencyLoopNoGo.indistinguishable` (:25) beweist, dass geschlossene Schleifen zwischen zwei beliebigen Raumzeiten (ν vs. μ) **ununterscheidbar** sind, sobald der Zyklus schließt — der zentrale operationelle Claim des Papers ist in dieser Stärke formal eingeschränkt/widerlegt. |
| C3 | N = N_SR + N_GR (Gl. 5) | §6 | nicht | keine Deklaration. |
| C4 | 43 Validierungstests, Tabellen 1.1–3.3 | §6.3 | nicht | numerischer Bestand, kein Lean-Bezug. |
| C5 | "In no case was the residual within the noise" | §6.3.5 | N/A | Behauptung. |

**Flag D054-F1**: C2 vs. `FrequencyLoopNoGo.indistinguishable`.

### D055 — ϕ as a Temporal Growth Function (4 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | R(θ) = a·φ^{θ/(π/2)}; jeder 90°-Schritt multipliziert den Radius mit φ | S. 1 | formalisiert | `SpiralRelativity.spiral_quarter` (:18) — exakt: spiral R θ = R·exp((2θ/π)·log φ) = R·φ^{θ/(π/2)}. |
| C2 | t ∝ log_φ(R)·θ | S. 2 | teilw. | `SpiralRelativity.spiral_log_index` (:120). |
| C3 | gravitative Modulation ϕ→ϕ′, Segmentdichte → Zeitdilatation | S. 3 | N/A | Konzept. |
| C4 | 2D/3D/4D-Einbettung | S. 2 | N/A | expositorisch. |

### D056 — Interpretation of Gravitational Redshift (4 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | Definitionen D1–D3 (lokale Frequenz, Photon-Invarianz, Segment) | §6 | N/A | Definitionen ohne Beweisinhalt. |
| C2 | **z = (v_emit/v_obs) − 1** (Axiom A3) | §6 | teilw. + Hinweis | **Tippfehler im Paper**: die Formel verwendet v (Geschwindigkeit) statt Frequenz; gemeint ist ν_emit/ν_obs. Analogon: `RindlerFrequencyCounterexample.redshift_nontrivial` (Lapse-Ratio strikt zwischen 0 und 1). |
| C3 | Pound–Rebka-Vereinfachung (Lemma L1) | §6 | N/A | physikalische Deutung. |
| C4 | **Satz T1: SSZ ist für alle getesteten Vorhersagen mathematisch äquivalent zu GR** | §6 | nicht | keine solche Äquivalenz-Deklaration im Bestand. |
| C5 | LBV-Anwendung (Korollar C1) | §6 | N/A | Konzept. |

### D064 — Maxwell Waves as Rotating Space (4 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | 1+3-Zerlegung; entartete Maxwell-Gleichungen mit θ/σ/ω-Terminen | §1 | nicht | grep `vorticity`/`helicity`/`polarization` (SSZ-Korpora): leer (third-party GRH-Treffer sind irrelevant). |
| C2 | **Dispersionsrelation Ω² ∓ ωΩ − c²k² = 0; Ω± = ω/2 ± ½√(ω²+4c²k²); schwache Rotation Ω± ≈ ck ± ω/2** | §3 | nicht + FLAG | die quadratische Gleichung und ihre exakten Wurzeln sind korrekt (verifiziert: Wurzeln ω/2 ± ½√(ω²+4c²k²), Summe = ω); **aber** die Behauptung über den schwachen Limes ist inkonsistent: die zwei gedruckten Näherungen ck±ω/2 summieren auf 2ck, während die Wurzeln der gedruckten quadratischen Gleichung auf ω summieren. (Für ω=c=k=1: echte Wurzeln 1.618 und −0.618, nicht 1.5 und 0.5.) |
| C3 | Helizitäts-Splitting ΔΩ≈ω; Polarisations-Rotation ½∫ω ds; v_g≈c | §4 | N/A | Konsequenzen. |
| C4 | ω(r) = ω₀(r₀/r)^p | §4 | N/A | Definition. |

**Flag D064-F1**: C2 (inkonsistente schwache-Näherung).

### D065 — Solution to the paradox of singularities (11 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | N(θ) = 4 + θ/(π/4)-Stufen; N(r) = N₀ + k·ln(r/a), k = 4/(bπ) = 1/ln φ | divers | formalisiert | `SpiralRelativity.spiral_log_index` (:120), `Phase.growth_step` (:84), `growth_fibonacci` (:94); die Identität k = 1/ln φ ist mit D035/D055 konsistent (verifiziert). |
| C2 | N(r) = N₀ + k·|ln(r/a)| (Betrag für r<1) | S. 6 | nicht | keine Deklaration des Betrag-Zweigs. |
| C3 | ρ = M/V(r), normiert ρ=1 | S. 7 | N/A | trivial. |
| C4 | obere Massengrenze durch Segmentkapazität | S. 7 | N/A | Konzept. |
| C5 | Newton-Verfahren auf x²−x−1 → ϕ; Fibonacci-Verhältnisse → ϕ | S. 1 (D066 parallel) | formalisiert | `Phase.fibonacci_ratio_selects_golden` (:117), `golden_unique_positive` (:78), `golden_sq` (:61). |
| C6 | diskrete Euler-Segmentierung e^{2πik/n} | S. 1 | teilw. | Analogon `Phase.phase_period` (:18), `phase` n:=n%4 (:12) (nur n=4). |

### D066 — On the complete metric of Black Holes (12 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | v_fall > c im Inneren; "c wird durch v_fall ersetzt" | §3.1, §7 | N/A | keine formale Mathematik; grep `vfall`/`superluminal`: leer. |
| C2 | F = m·Δv_fall/Δt_fall | §5.1 | N/A | Definitions-umbennung. |
| C3 | v_fall = λ·f (Segmentgröße aus Radiowellen) | §5.2 | N/A | Definition. |
| C4 | Newton → ϕ; goldener Schnitt in Newton/Einstein | §1 | teilw. | `Phase.fibonacci_ratio_selects_golden`, `golden_sq`; historische Newton-Aussage expositorisch. |
| C5 | Sigalotti-Mejías (2006): goldener Rechteck → Lorentz-Faktor | §2 | N/A | externes Referat. |
| C6 | ANITA-Anomalie als segmentales Echo | §6 | N/A | Spekulation. |
| C7 | Metrik nahe BH ~ Nukleardetonations-Energiedichte | Abstract, §5.3 | N/A | Analogie. |

### D068 — Testing Curvature-Induced Spectral Mode Selection (11 S.)

| # | Aussage | Fundstelle | Klassifikation | Beleg |
|---|---|---|---|---|
| C1 | H₀/H₁ (Spektralselektion jenseits gemeinsamer Rotverschiebung) | §4 | N/A | Präregistrierungs-Protokoll. |
| C2 | **ein gemeinsamer Rotverschiebungsfaktor kann keine spektrale Mode-Selektion erzeugen** | §2, §12 | formalisiert | `Frequency.common_redshift_ratio : (D*a)/(D*b) = a/b` (Frequency.lean:86), `common_redshift_preserves_order` (:89) — der Kommentar im Korpus zitiert ausdrücklich "TestingCurvature pp. 2–4". |
| C3 | Observablen ρ(r,ω), IPR, Mode-Tracking C_nm, Gates G00–G80 | §5–9 | nicht | grep `Aubry`/`AAH`/`inverseParticipation`/`IPR`: leer. |
| C4 | ϕ_AAHR = (√5−1)/2 nur als Benchmark-Parameter | §10 | N/A | Explicit Non-Claim. |
| C5 | Molekülzonen-Kette ρ→J_ν→Γ_X→n_X→I_ν | §11 | N/A | Programm. |

## 3. Grep-Negative (Beleg für "nicht formalisiert")

Für jede der folgenden Termenfamilien wurde der **gesamte** Lean-Bestand (2273 Dateien) durchsucht;
TrefferQUOTE nur in Third-Party-GRH-Modulen (irrelevant) oder keine:

- `Langer` (nur RadialSchrodingerTransform — dort aber positive Treffer, s. D038), `WKB`, `Bohr`,
  `Coulomb` (als Deklaration), `groupVelocity`/`v_group`, `vorticity`, `helicity`,
  `polarization` (SSZ-Korpora), `Birkhoff`, `censorship`/`Censorship`, `nebula`/`Nebula`,
  `molecular`, `gammaSeg`/`γ_seg`, `segmentDensity`, `planck`/`Planck` (als Deklaration),
  `ANITA`, `Aubry`/`AAH`, `inverseParticipation`, `DSSZ`/`Dssz`, `radialScaling`, `shapiro`/`Shapiro`,
  `travelTime`, `superluminal`, `vfall`/`v_fall`, `whiteHole`, `GRB`, `chemicalHorizon`,
  `spiralArc`/`arcLength`, `Bingsi`, `grover`, S2-Frequenzen (138394255537000/134920458147000),
  `cos(π/5)`-Identität, `42` (als N_max).

Anmerkung: `jet`-Treffer (26 Dateien) sind mathematische Taylor-Jets (SSZTraversalDensity,
SSZMetricReconstruction), **keine** astrophysikalischen Jets.

## 4. Flag-Register (mathematisch falsche / inkonsistente Aussagen)

| # | Einheit | Aussage | Befund |
|---|---|---|---|
| F1 | D035, D044, D046, D048 | **2ϕ = π** | FALSCH (2ϕ=3.23607, π=3.14159). Der Lean-Bestand beweist `pi_lt_two_golden : π < 2·golden` (SpiralRelativity.lean:116) als strenge Ungleichung. Die Paper-Ableitung "2ϕ = ½·½·2π" setzt stillschweigend ϕ=π/4≈0.785 voraus. |
| F2 | D048 | r(π) = e^{(ϕ/2π)·2π} = 1 | FALSCH nach der eigenen Formel: e^ϕ ≈ 5.043 (bzw. e^{ϕ/2}≈2.246), nie 1. |
| F3 | D048 | P = 4ϕ = 2π (Einheitskreis) | FALSCH (4ϕ=6.472 ≠ 6.283). |
| F4 | D064 | schwache Rotation Ω± ≈ ck ± ω/2 | inkonsistent mit der eigenen quadratischen Gleichung (Wurzelsumme ω, nicht 2ck). |
| F5 | D053 | Δv ≈ 0.11·v₀ ≈ 5 km/s | internal inkonsistent (erzwingt v₀≈45 km/s vs. eigene 14–16 km/s). |
| F6 | D053 | M_core ≈ 8.7 M⊙ aus (c²/G)∫γ dr | dimensions/numerisch unplausibel (~9.4×10¹³ M⊙ ohne Normierung). |
| F7 | D052 | "exact match" 21-cm-Linie | 0.37 % daneben und zirkulär (Identität, keine Vorhersage; vgl. `wavelength_input_reproduces_c_over_lambda`). |
| F8 | D042 | v_total = v_fall + v_eigen | galileisch; widerspricht `PhysicalLimits.velocity_add_regular`. |
| F9 | D054 | Schleifenrest = Krümmungsindikator | durch `FrequencyLoopNoGo.indistinguishable` formal eingeschränkt (geschlossene Schleifen raumzeitunabhängig). |
| F10 | D044 | reziproke Beobachtung "beide können Recht haben" | durch `Frequency.inverse_ratios_conflict` (N/M=M/N ⟹ N=M) formal eingeschränkt. |
| F11 | D046 | k→0: π_Spiral → ∞ "and classical expect π" | internal inkonsistent (0/0). |
| F12 | D046 | N→∞ ⟹ r→1; π_eff → 3.141 | FALSCH (für λ>0: r→0, π_eff→0). |
| F13 | D046 | N_max ≈ 42 | Numerologie (s₀-freie Wahl); das Paper selbst ironisiert. |
| — | D056 | z = (v_emit/v_obs)−1 | Tippfehler (v statt ν); inhaltlich als Frequenz-Verhältnis lesbar. |

## 5. Gesamturteil

- **Hash-Integrität**: 17/17 PDFs matchen das Register; keine Abweichung.
- **Formale Abdeckung dieser Charge ist gering und selektiv**: Die direkt formalisierten Gehalte
  (15 von 108 Aussagen) konzentrieren sich auf die algebraischen Kernformeln der Segment-Theorie
  (clockRate N=4/N, ξ, strukturelle Frequenz, Spiral-Identitäten, Langer-Transform, Loop-NoGo,
  common-redshift-NoGo, Sagnac-Algebra) — diese sind in **CarmenCore**, **SSZ-Verwandt**,
  **traversal-uhr** und **Mathverify** formalisiert, also gerade **nicht** in den beiden im Auftrag
  genannten Korpus-Verzeichnissen.
- **17 Flags**, davon 6 als nachweislich falsch (F1–F3, F7, F8, F12) bzw. internal inkonsistent
  (F4, F5, F6, F11) zu werten; die dominierende falsche Konstante ist **2ϕ=π**, die in vier Papers
  (D035, D044, D046, D048) als "Herleitung" erscheint und vom Lean-Bestand als strenge
  Ungleichung π<2ϕ widerlegt wird.
- **Keine Datei außer dieser Auditudatei wurde verändert**; keine Git-Zustandsänderung.
---

# Originalarbeiten · Gegenprüfung der ersten Erfassung vom 13. Dezember 2026

KI-assistierter Arbeitsstand. Die ursprüngliche Fassung 64961f9 bleibt lokal.
Die Zahlen dokumentieren ihre Klassifikationen. Die Beweislage ist separat zu prüfen.

## Warum die Summen auseinanderlaufen

Die Summenzeile nennt 108 und verteilt 98 auf vier Kategorien (15, 26, 16, 41).
Die 17 Übersichtszeilen liefern dagegen 112 und verteilen 99 (15, 27, 16, 41),
wenn bei D042 die 3 aus „3 (+1)“ gelesen wird. Sie nennen 17 Markierungen.
Zwei unabhängige Auswertungen der C-Zeilen ergeben die folgende Rekonstruktion.
Die Kategorien weichen in D038, D042, D046, D052, D053, D064 und D065 von der Übersicht ab.

| ID | Seiten | Zeilen | formal alt | teilweise alt | ohne alt | N/A alt | nur Flag | alle markiert | Zuordnung |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| D035 | 11 | 7 | 2 | 2 | 1 | 2 | 0 | 1 | C1→F1 |
| D038 | 12 | 6 | 3 | 0 | 3 | 0 | 0 | 0 | – |
| D040 | 11 | 7 | 0 | 5 | 2 | 0 | 0 | 0 | – |
| D042 | 6 | 4 | 0 | 0 | 0 | 4 | 0 | 1 | C1→F8 |
| D044 | 34 | 11 | 3 | 4 | 1 | 2 | 1 | 2 | C1→F10, C6→F1 |
| D046 | 9 | 8 | 0 | 1 | 0 | 1 | 6 | 6 | C2→F11, C3→F1, C4→F12, C5→F12, C6→F13, C8→F1 |
| D047 | 6 | 4 | 1 | 2 | 0 | 1 | 0 | 0 | – |
| D048 | 24 | 9 | 0 | 1 | 1 | 5 | 2 | 3 | C1→F1, C5→F2, C9→F3 |
| D052 | 14 | 9 | 2 | 5 | 0 | 2 | 0 | 1 | C2→F7 |
| D053 | 27 | 11 | 0 | 1 | 4 | 4 | 2 | 2 | C4→F5, C5→F6 |
| D054 | 11 | 5 | 1 | 0 | 2 | 1 | 1 | 1 | C2→F9 |
| D055 | 4 | 4 | 1 | 1 | 0 | 2 | 0 | 0 | – |
| D056 | 4 | 5 | 0 | 1 | 1 | 3 | 0 | 0 | – |
| D064 | 4 | 4 | 0 | 0 | 2 | 2 | 0 | 1 | C2→F4 |
| D065 | 11 | 6 | 2 | 1 | 1 | 2 | 0 | 0 | – |
| D066 | 12 | 7 | 0 | 1 | 0 | 6 | 0 | 0 | – |
| D068 | 11 | 5 | 1 | 0 | 1 | 3 | 0 | 0 | – |
| Gesamt | 211 | 112 | 16 | 25 | 19 | 40 | 12 | 18 | 13 Themen |

100 Zeilen haben eine Grundkategorie. 12 enthalten nur einen Prüfhinweis und bleiben
hinsichtlich der ursprünglichen Kategorie unbestimmt. Sechs tragen beides (D035 C1,
D042 C1, D044 C1, D048 C5, D052 C2, D064 C2). Die 13 Themen betreffen 16 Paare aus
Dokument und Thema. In D046 betreffen F1 und F12 jeweils zwei Zeilen. Der Schreibfehler
in D056 C2 ist separat. Zehn eindeutig fehlende Sätze lassen sich aus diesen Daten
nicht bestimmen.

## Prüfgrenzen und Korrekturen

Der Hashabgleich aller 17 PDF-Dateien und aller 17 Extrakte sowie die seitenweise
Suche nach Gleichungen sichern die Quellenzuordnung. Eine Sammelzeile kann mehrere
Behauptungen enthalten. Ein Suchtreffer kann auch bloß eine Definition sein. Die 112
Zeilen sind weder eine vollständige Extraktion noch mit den 252 Einträgen der
ersten sieben Arbeiten als Abdeckungsquote vergleichbar. Die 16 alten Zuordnungen
gelten bis zur Einzelprüfung der Zieltypen ausschließlich als historische Angaben.

- F1, F3, F10–F13 werden im [Winkelabgleich](../../ssz/originale/Winkel.md) geprüft.
  In D035 S. 1 ist der Winkel π/2. Die reziproken Verhältnisse in D044 S. 10
  sind bei positiven Größen kompatibel. Ein Widerspruch erfordert weitere Prämissen.
- F2 wird in [D048](../../ssz/originale/Spirale.md) mit beiden Normierungen behandelt.
- F4–F8 werden im [Gleichungsabgleich](../../ssz/originale/P3_Originalpruefung.md) geprüft.
- F9 betrifft D054 S. 1, 3, 7–9. Für positive Knotenfrequenzen ist
  log(A/B)+log(B/C)+log(C/A) = log(1) = 0. Der Beweis
  [closed_chain](../../../eigen/ssz-verwandt/uhren-frequenz/2bc6f84b97c2/FrequencyLoopNoGo.lean)
  gilt für beliebige geschlossene Folgen mit denselben Knotenwerten.
  Unabhängige Messungen pro Kante müssen diese Voraussetzung nicht erfüllen.
  Ein Residuum allein identifiziert keine Krümmung. Die Verbindung von Messprotokoll,
  Fehlergrenzen und geometrischem Transport bleibt offen.

Die [neuen Module](../../ssz/originale/README.md) unterscheiden Beweise, Gegenbeispiele
und verbleibende Modellannahmen. Die Vollständigkeit aller 24 Arbeiten bleibt offen.

## Zeilenschlüssel zur Nachzählung

Je Dokument in der Reihenfolge C1, C2, … stehen F, T, O, N, X für formal, teilweise, ohne, N/A und nur Hinweis. Die F-Nummern der Themen stehen getrennt in der Übersicht.

- D035 `TFTFONN`
- D038 `FFFOOO`
- D040 `TOTOTTT`
- D042 `NNNN`
- D044 `FFTTNXTFOTN`
- D046 `TXXXXXNX`
- D047 `FTTN`
- D048 `XONNTNNNX`
- D052 `FFTTTTTNN`
- D053 `OOOXXONTNNN`
- D054 `FXOON`
- D055 `FTNN`
- D056 `NTNON`
- D064 `OONN`
- D065 `FONNFT`
- D066 `NNNTNNN`
- D068 `NFONN`

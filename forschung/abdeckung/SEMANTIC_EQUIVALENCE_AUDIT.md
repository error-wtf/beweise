# Semantische Äquivalenz: Manuskriptaussage und Lean-Typ

Je Aussage mit Lean-Bezug: die Aussage, der elaborierte Typ aus dem Replay-Beleg, die vom Auditor bestimmte Beziehung und seine Begründung. EXACT heißt gleich starker, inhaltlich gleicher Satz; WEAKER heißt, der Lean-Satz ist schwächer als die Manuskriptaussage (Spezialfall, schwächere Folgerung); PART heißt, er deckt nur einen Schritt. Nur EXACT mit kernelgeprüftem Satz zählt als vollständig formalisiert.

## D008-C004 (D008)

Aussage: Für die Nullstrom-Realisierung gilt die Kette M²c⁴ = −c²P·P = E² − E_vec^T G E_vec = (8/3)∑_{i<j} E_iE_j mit E=∑E_i, P=∑p_i, G=4I/3−J/3, E_vec=(E_0,E_1,E_2,E_3)^T. Das Zitat gibt die erste Zeile der Anzeige (Zeile 19) wieder; die letzte Teilgleichung '=(8/3)∑_{i<j}E_iE_j' steht in Zeile 20.

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV21.contrast_mass` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (a b c d : ℝ),
  SSZV21.massSq a b c d = (a + b + c + d) ^ 2 - (4 / 3 * (a * a + b * b + c * c + d * d) - 1 / 3 * (a + b + c + d) ^ 2)`
  - Begründung: Lean beweist kernelgeprüft und in voller Allgemeinheit die letzte Teilgleichung der Kette: massSq a b c d = (a+b+c+d)² − ((4/3)·(a²+b²+c²+d²) − (1/3)·(a+b+c+d)²), d. h. Paarsumme = G-Form. Dabei ist massSq in der Quelle (PhaseMass.lean, def SSZV21.massSq) direkt als (8/3)·∑_{i<j} definiert, während die Manuskriptdefinition von M²c⁴ über −c²P·P läuft; die Identifikation ist in Lean nicht vorhanden. Nicht abgedeckt ist daher die Kopplung an den Viererimpuls (−c²P·P = G-Form), weil Basis und P in Lean fehlen; daher keine EXACT-Zuordnung.

## D008-C006 (D008)

Aussage: Äquivalenz: bei E>0 und nichtnegativen Gewichten ist M=0 genau dann, wenn genau eines der vier Gewichte positiv ist (alle übrigen null).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV21.pure_mass` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (a : ℝ), SSZV21.massSq a 0 0 0 = 0`
  - Begründung: Lean beweist kernelgeprüft nur den Spezialfall einer Richtung: massSq a 0 0 0 = 0 für alle a (ein Gewicht positiv, drei null; Permutationen fehlen). Die Umkehrrichtung (massSq=0 ⟹ höchstens ein positives Gewicht) ist nicht bewiesen.
- `SSZV21.mass_nonneg` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ SSZV21.massSq a b c d`
  - Begründung: Hilfsresultat: massSq ≥ 0 bei nichtnegativen Gewichten; untermauert die Argumentation, beweist aber weder die Äquivalenz noch die Eindeutigkeit.

## D008-C009 (D008)

Aussage: Mit r_i=E_i/E und ∑r_i=1 gilt M²c⁴/E² = 1 − (4/3)∑_i(r_i−1/4)². Das Zitat gibt die Anzeige (Zeile 26) wieder, eingeleitet mit 'Mit r_i=E_i/E, ∑r_i=1 erhält man' (Zeile 24).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV21.mass_max_identity` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (a b c d : ℝ),
  (a + b + c + d) ^ 2 - SSZV21.massSq a b c d =
    4 / 3 *
      ((a - (a + b + c + d) / 4) ^ 2 + (b - (a + b + c + d) / 4) ^ 2 + (c - (a + b + c + d) / 4) ^ 2 +
        (d - (a + b + c + d) / 4) ^ 2)`
  - Begründung: Lean beweist die unnormalisierte Kernidentität (a+b+c+d)² − massSq a b c d = (4/3)·∑(a_i−(a+b+c+d)/4)² für alle reellen a,b,c,d — dieselbe Algebra, aber ohne die Normalisierung; die Normalform folgt erst durch einen zusätzlichen Divisionsschritt, der in Lean nicht ausgeführt ist.
- `SSZV21.scale_mass` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (r a b c d : ℝ), SSZV21.massSq (r * a) (r * b) (r * c) (r * d) = r ^ 2 * SSZV21.massSq a b c d`
  - Begründung: Liefert die Skalierung massSq(r·E)=r²·massSq(E), mit der die Division durch E² zur r-Form wird; der Normalisierungsschritt selbst ist nicht formalisiert.

## D008-C010 (D008)

Aussage: Das Maximum von Mc² bei festem E ist E, erreicht genau (und nur) bei vier gleichen Gewichten E_i=E/4; zugrunde liegt die Identität aus C009.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV21.mass_max_identity` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (a b c d : ℝ),
  (a + b + c + d) ^ 2 - SSZV21.massSq a b c d =
    4 / 3 *
      ((a - (a + b + c + d) / 4) ^ 2 + (b - (a + b + c + d) / 4) ^ 2 + (c - (a + b + c + d) / 4) ^ 2 +
        (d - (a + b + c + d) / 4) ^ 2)`
  - Begründung: Hilfsidentität, aus der das Maximum in zwei Elementarschritten folgt; Lean beweist die Identität, aber weder die Maximalität noch die Eindeutigkeit ('genau für').
- `SSZV21.equal_mass` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (a : ℝ), SSZV21.massSq a a a a = 16 * a ^ 2`
  - Begründung: Instanz des Gleichheitsfalls: massSq a a a a = 16a², also mit E=4a gerade massSq=E²; die Umkehrung ('nur dann') fehlt.

## D008-C013 (D008)

Aussage: Für E_i = m + a·f_i + b·g_i + d·h_i aus V18 mit f=(1,0,−1,0), g=(0,1,0,−1), h=(1,−1,1,−1) — also E=(m+a+d, m+b−d, m−a+d, m−b−d) — gilt M²c⁴ = 16m² − (8/3)(a²+b²) − (16/3)d². Das Zitat gibt die Anzeige (Zeile 30) wieder; der Ansatz steht in Zeile 28 ('Für E_i=… folgt').

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV21.mode_mass` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (m a b d : ℝ),
  SSZV21.massSq (m + a + d) (m + b - d) (m - a + d) (m - b - d) = 16 * m ^ 2 - 8 / 3 * (a ^ 2 + b ^ 2) - 16 / 3 * d ^ 2`
  - Begründung: Lean beweist kernelgeprüft exakt diese Formel in voller Allgemeinheit über m,a,b,d — aber für das per Definition gleichgesetzte Objekt massSq (Paarsumme als Definition), während die Manuskriptaussage über M²c⁴=−c²P·P läuft; die Brücke (Kern von C004) fehlt in Lean. Daher keine EXACT-Zuordnung trotz identischer Formel.

## D008-C016 (D008)

Aussage: Bei genau k gleich gewichteten aktiven Labels (übrige Gewichte null) gilt Mc²/E = √(4(k−1)/(3k)); Zusatz: dies ist keine quantisierte Massenskala.

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV21.equal_mass` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (a : ℝ), SSZV21.massSq a a a a = 16 * a ^ 2`
  - Begründung: Instanz k=4: massSq a a a a=16a² mit E=4a gibt Mc²/E=1, übereinstimmend mit √(4·3/(3·4))=1; der allgemeine k-Beweis fehlt in der Lean-Gruppe.

## D008-C029 (D008)

Aussage: Gemeinsame Skalierung aller Energien mit λ>0 skaliert die Masse linear: M'=λM. (Die Permutationsinvarianz ist als C030 separat erfasst.)

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV21.scale_mass` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (r a b c d : ℝ), SSZV21.massSq (r * a) (r * b) (r * c) (r * d) = r ^ 2 * SSZV21.massSq a b c d`
  - Begründung: Lean beweist die Quadrat-Identität massSq(r·E)=r²·massSq(E) für alle reellen r — den Kern der Aussage; der Schluss auf M'=λM (Wurzel, Vorzeichen, λ>0) und die Objekt-Brücke zu M fehlen, daher nicht EXACT.
- `SSZV21.mass_nonneg` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ SSZV21.massSq a b c d`
  - Begründung: Liefert massSq≥0 für nichtnegative Gewichte — die Vorzeichenunterlage des Wurzelschlusses.

## D008-C031 (D008)

Aussage: Wird im bedingten FLRW-Modell von V20 der Ansatz E_i(n)=E_i(0)·φ^{−n} angenommen, folgt algebraisch M_n=M_0·φ^{−n} für den lokalen gemeinsamen Rahmen.

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV21.scale_mass` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (r a b c d : ℝ), SSZV21.massSq (r * a) (r * b) (r * c) (r * d) = r ^ 2 * SSZV21.massSq a b c d`
  - Begründung: Liefert die Quadrat-Skalierung massSq(r·E)=r²·massSq(E), aus der mit r=φ^{−n} die Behauptung folgt; die φ^{−n}-Instanziierung, der Wurzelschritt und der lokale Rahmen sind nicht formalisiert.

## D008-C044 (D008)

Aussage: Reproduktions- und Werkzeugstand: SymPy-Tests (reference/check_v21.py) prüfen die algebraischen Identitäten, nicht die physikalischen Annahmen; die Lean-Entwürfe sind laut Manuskript (Stand 9.12.2026) nicht kernelzertifiziert, Lean/Lake und Nanoda standen nicht zur Verfügung; außerdem: V20 wird unverändert archiviert, keine empirische oder vollständige externe Prioritätsprüfung.

Status NUMERICAL_ONLY, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV21.contrast_mass` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (a b c d : ℝ),
  SSZV21.massSq a b c d = (a + b + c + d) ^ 2 - (4 / 3 * (a * a + b * b + c * c + d * d) - 1 / 3 * (a + b + c + d) ^ 2)`
  - Begründung: Lean beweist kernelgeprüft die betreffende Identität; die Aussage selbst ist eine Feststellung zur SymPy-Reproduktion, kein Lean-Gegenstand, daher nur PART. Betrifft die Paarform-Identität (C004).
- `SSZV21.mass_max_identity` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (a b c d : ℝ),
  (a + b + c + d) ^ 2 - SSZV21.massSq a b c d =
    4 / 3 *
      ((a - (a + b + c + d) / 4) ^ 2 + (b - (a + b + c + d) / 4) ^ 2 + (c - (a + b + c + d) / 4) ^ 2 +
        (d - (a + b + c + d) / 4) ^ 2)`
  - Begründung: Lean beweist kernelgeprüft die betreffende Identität; die Aussage selbst ist eine Feststellung zur SymPy-Reproduktion, kein Lean-Gegenstand, daher nur PART. Betrifft die Maximums-Identität (C009).
- `SSZV21.mode_mass` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (m a b d : ℝ),
  SSZV21.massSq (m + a + d) (m + b - d) (m - a + d) (m - b - d) = 16 * m ^ 2 - 8 / 3 * (a ^ 2 + b ^ 2) - 16 / 3 * d ^ 2`
  - Begründung: Lean beweist kernelgeprüft die betreffende Identität; die Aussage selbst ist eine Feststellung zur SymPy-Reproduktion, kein Lean-Gegenstand, daher nur PART. Betrifft die Moden-Identität (C013).
- `SSZV21.scale_mass` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V21/PhaseMass`)
  - Typ: `∀ (r a b c d : ℝ), SSZV21.massSq (r * a) (r * b) (r * c) (r * d) = r ^ 2 * SSZV21.massSq a b c d`
  - Begründung: Lean beweist kernelgeprüft die betreffende Identität; die Aussage selbst ist eine Feststellung zur SymPy-Reproduktion, kein Lean-Gegenstand, daher nur PART. Betrifft die Skalierungsidentität (C029, C031).

## D016-C007 (D016)

Aussage: Für alle i, j in {0,1,2,3} gilt C_ij = E(Y_i Y_j) = (1/4)·Kronecker-delta_ij - 1/16; also Diagonale C_ii = 3/16 und Randwerte C_ij = -1/16 fuer i ungleich j.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V17.variance_quarter` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V17/PhaseRelations`)
  - Typ: `1 / 4 - (1 / 4) ^ 2 = 3 / 16`
  - Begründung: Lean bestätigt nur die skalare Diagonalrechnung 1/4 - (1/4)^2 = 3/16 in Q, also den Zahlenwert C_ii; die Verbindung zur Kovarianz E(Y_i Y_i) der im Manuskript definierten Groessen fehlt im Lean-Satz voellig.
- `SSZ.V17.covariance_distinct` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V17/PhaseRelations`)
  - Typ: `-1 / 4 * (1 / 4) = -1 / 16`
  - Begründung: Lean bestätigt nur die skalare Randrechnung -(1/4)·(1/4) = -1/16, also den Zahlenwert C_ij fuer i ungleich j; Ω, X_i, Y_i und die Erwartung kommen im Lean-Satz nicht vor.

## D016-C008 (D016)

Aussage: Normierte Korrelationsmatrix G_ij = C_ij/(3/16) = (4/3)·delta_ij - 1/3; Diagonale 1, Paareintraege -1/3.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V17.normalized_distinct` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V17/PhaseRelations`)
  - Typ: `-1 / 16 / (3 / 16) = -1 / 3`
  - Begründung: Lean bestätigt nur den skalaren Normierungswert (-1/16)/(3/16) = -1/3, also den Paareintrag; die Matrix G und ihre Normierung aus C fehlen im Lean-Satz.

## D016-C010 (D016)

Aussage: Folgerungen aus der Projektordarstellung: G·1 = 0; G^2 = (4/3)·G; Spektrum von G ist (0, 4/3, 4/3, 4/3).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V17.centered_row_sum` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V17/PhaseRelations`)
  - Typ: `1 + 3 * (-1 / 3) = 0`
  - Begründung: Lean bestätigt nur die skalare Zeilensumme 1 + 3·(-1/3) = 0, d. h. den numerischen Inhalt von G·1 = 0 fuer eine Zeile mit Diagonale 1 und drei Paareintraegen -1/3; die Matrixaussage G·1 = 0 als solche ist im Lean-Satz nicht formalisiert.
- `SSZ.V17.simplex_eigenvalue` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V17/PhaseRelations`)
  - Typ: `∀ (x y z w : ℝ), x + y + z + w = 0 → x - y / 3 - z / 3 - w / 3 = 4 * x / 3`
  - Begründung: Lean bestätigt die Komponentenrechnung (G·u)_1 = 4x/3 fuer u = (x,y,z,w) mit x+y+z+w = 0 - den Schritt zum Eigenwert 4/3 auf dem Kontrastraum; die Spektralaussage spec G = (0,4/3,4/3,4/3) als Ganzes fehlt.

## D016-C024 (D016)

Aussage: Es gibt zentrierte zyklische Gram-Matrizen mit Diagonale 1, parametrisiert durch die erste Nebenbeziehung p und die Gegenbeziehung q = -1 - 2p (Zentrierung: Zeilensumme null).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V17.cyclic_centering` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V17/PhaseRelations`)
  - Typ: `∀ (p q : ℝ), 1 + 2 * p + q = 0 → q = -1 - 2 * p`
  - Begründung: Lean beweist die reine Skalarumformung 1 + 2p + q = 0 -> q = -1 - 2p ueber R; die zentrierte zyklische Gram-Matrix, ihre Gestalt und ihre Zeilensumme sind im Lean-Satz nicht formalisiert.

## D016-C027 (D016)

Aussage: Spezialfaelle der Familie: p = 0 liefert Rang zwei (planare Viertelphase); p = -1 liefert Rang eins; p = -1/3 liefert den regulaeren Simplex.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V17.equal_offdiag` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V17/PhaseRelations`)
  - Typ: `∀ (q : ℝ), 1 + 3 * q = 0 → q = -1 / 3`
  - Begründung: Lean beweist den skalaren Schritt 1 + 3q = 0 -> q = -1/3, der im Fall gleicher Neben- und Gegenbeziehung (p = q) den Simplexwert -1/3 liefert; die Rangaussagen und die Matrixfamilie fehlen im Lean-Satz.

## D016-C035 (D016)

Aussage: Allgemeine Labelzahl: Fuer m gleich gewichtete exklusive Labels gilt G = m·(I_m - (1/m)·11^T)/(m-1) mit Rang m-1 (Verallgemeinerung des Vierphasenfalls).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V17.generic_simplex` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V17/PhaseRelations`)
  - Typ: `∀ (m q : ℝ), m > 1 → 1 + (m - 1) * q = 0 → q = -1 / (m - 1)`
  - Begründung: Lean beweist den skalaren Schritt 1 + (m-1)·q = 0 -> q = -1/(m-1) unter m > 1; die allgemeine m-Label-Gram-Matrix, ihre Gestalt m(I_m - 11^T/m)/(m-1) und der Rang m-1 fehlen im Lean-Satz.

## D016-C044 (D016)

Aussage: Unter der bedingten Bruecke (C043) gilt fuer verschiedene Labels die Paarbeziehung q = -1/3 und die Kernentwicklung C_q(β) = -β^2/9 + O(β^4).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V17.equal_offdiag` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V17/PhaseRelations`)
  - Typ: `∀ (q : ℝ), 1 + 3 * q = 0 → q = -1 / 3`
  - Begründung: Lean liefert nur den skalaren Schritt 1 + 3q = 0 -> q = -1/3 zur Zahl q = -1/3; die bedingte Bruecke, die Kerne K_q(β) und die Entwicklung C_q(β) = -β^2/9 + O(β^4) sind im Lean-Satz nicht formalisiert.

## D025-C010 (D025)

Aussage: Hilfsidentität: Für positive A,B gilt 1/(AB) = ∫_0^1 [uA+(1−u)B]^{-2} du, angeblich durch direkte Integration, auch für den Grenzfall A=B.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.V16.reciprocal_difference` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `∀ (a b : ℝ), a ≠ 0 → b ≠ 0 → 1 / b - 1 / a = (a - b) / (a * b)`
  - Begründung: beweist die algebraische Differenz 1/b − 1/a = (a−b)/(ab), die beim Einsetzen der Stammfunktion an den Integrationsgrenzen benutzt wird; die Integralidentität selbst ist nicht formalisiert.

## D025-C012 (D025)

Aussage: Isotropes Integral: E_e[(1−b e·w)^{-2}] = (1−b²|w|²)^{-1} für gleichmäßig verteiltes e ∈ S² (drei Dimensionen).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.V16.denom` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-V16/Correlation`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 6)`
  - Begründung: Lean definiert mit denom b q u = 1−b²+2b²(1−q)u(1−u) genau den Nenner 1−b²|w|² des behaupteten Werts; der Erwartungswert über die Sphäre und seine Gleichheit sind nicht formalisiert.

## D025-C013 (D025)

Aussage: Integraldarstellung: K_q(b) = ∫_0^1 du/(1−b²+2b²(1−q)u(1−u)) für |b|<1 und q∈[−1,1], aus den drei benannten Hilfsidentitäten mittels Fubini.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.V16.denom` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-V16/Correlation`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 6)`
  - Begründung: der Integrand der behaupteten Darstellung ist 1/denom b q u; die Integralgleichung für K_q ist nicht formalisiert (K_q existiert in Lean nicht).

## D025-C016 (D025)

Aussage: Reihenentwicklung: Mit D = 1−b²+2b²(1−q)u(1−u) gilt 1−b² ≤ D ≤ 1; gleichmäßige Konvergenz auf |b| ≤ r < 1 erlaubt gliedweise Integration der geometrischen Reihe: K_q = 1 + ((2+q)/3)b² + ((7+6q+2q²)/15)b⁴ + O(b⁶); C_q = (q/3)b² + ((−2+18q+6q²)/45)b⁴ + O(b⁶).

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.V16.denom` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-V16/Correlation`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 6)`
  - Begründung: D = denom b q u ist die definierte Größe; die obere Schranke D ≤ 1 und der Reihensatz sind nicht formalisiert.
- `CarmenCore.V16.denom_lower` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `∀ (b q u : ℝ), q ≤ 1 → 0 ≤ u → u ≤ 1 → 1 - b ^ 2 ≤ CarmenCore.V16.denom b q u`
  - Begründung: beweist exakt die untere Schranke 1−b² ≤ D für q ≤ 1, u ∈ [0,1], wie im Manuskript angegeben.
- `CarmenCore.V16.second_covariance` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `∀ (q : ℝ), (2 + q) / 3 - 2 / 3 = q / 3`
  - Begründung: beweist den Subtraktionsschritt (2+q)/3 − 2/3 = q/3 hinter dem b²-Koeffizienten von C_q.
- `CarmenCore.V16.fourth_covariance` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `∀ (q : ℝ), (7 + 6 * q + 2 * q ^ 2) / 15 - (2 / 5 + 1 / 9) = (-2 + 18 * q + 6 * q ^ 2) / 45`
  - Begründung: beweist den Subtraktionsschritt (7+6q+2q²)/15 − (2/5+1/9) = (−2+18q+6q²)/45 hinter dem b⁴-Koeffizienten von C_q.

## D025-C018 (D025)

Aussage: Orthogonale feste Richtungen (q = 0): C_0 = −2b⁴/45 + O(b⁶), also nicht identisch null.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.V16.fourth_orthogonal` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `(-2 + 18 * 0 + 6 * 0 ^ 2) / 45 = -2 / 45`
  - Begründung: beweist die Spezialisierung des b⁴-Koeffizienten auf q=0: (−2)/45 = −2/45; die Aussage über C_0 selbst ist nicht formalisiert.

## D025-C020 (D025)

Aussage: Satz (endliche Inversion): Für festes 0<|b|<1 ist q ↦ K_q(b) eine Bijektion von [−1,1] auf [I,G]; durch Differentiation unter dem Integral gilt ∂_qK_q = ∫_0^1 2b²u(1−u)/D² du mit den Schranken b²/3 ≤ ∂_qK_q ≤ b²/(3(1−b²)²).

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.V16.denom_positive` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `∀ (b q u : ℝ), b ^ 2 < 1 → q ≤ 1 → 0 ≤ u → u ≤ 1 → 0 < CarmenCore.V16.denom b q u`
  - Begründung: positivity des Nenners D (b²<1, q≤1): Wohldefiniertheitsbaustein der Integraldarstellung.
- `CarmenCore.V16.denom_strict` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `∀ (b q r u : ℝ), b ≠ 0 → q < r → 0 < u → u < 1 → CarmenCore.V16.denom b r u < CarmenCore.V16.denom b q u`
  - Begründung: streng punkweise Ordnung des Nenners für q<r, 0<u<1 — Baustein der strengen Monotonie von q ↦ K_q.
- `CarmenCore.V16.kernel_pair_difference` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `∀ (b q r u : ℝ),
  CarmenCore.V16.denom b q u ≠ 0 →
    CarmenCore.V16.denom b r u ≠ 0 →
      1 / CarmenCore.V16.denom b r u - 1 / CarmenCore.V16.denom b q u =
        2 * b ^ 2 * (r - q) * u * (1 - u) / (CarmenCore.V16.denom b q u * CarmenCore.V16.denom b r u)`
  - Begründung: explizite punkweise Differenz der Kernintegranden — quantitativer Baustein der Monotonie- und Stabilitätsargumentation.
- `CarmenCore.V16.denom_lower` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `∀ (b q u : ℝ), q ≤ 1 → 0 ≤ u → u ≤ 1 → 1 - b ^ 2 ≤ CarmenCore.V16.denom b q u`
  - Begründung: untere Schranke für D, wie im Text für die Schranken von ∂_qK_q verwendet.

## D025-C021 (D025)

Aussage: Quantitative Stabilität (Mittelwertsatz): |q_1−q_2| ≤ 3|K_1−K_2|/b² für zwei zulässige Kernwerte bei gleichem b.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.V16.kernel_pair_difference` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `∀ (b q r u : ℝ),
  CarmenCore.V16.denom b q u ≠ 0 →
    CarmenCore.V16.denom b r u ≠ 0 →
      1 / CarmenCore.V16.denom b r u - 1 / CarmenCore.V16.denom b q u =
        2 * b ^ 2 * (r - q) * u * (1 - u) / (CarmenCore.V16.denom b q u * CarmenCore.V16.denom b r u)`
  - Begründung: punkweise quantitative Differenz der Kernintegranden; die globale Mittelwertsatz-Schranke ist nicht formalisiert.
- `CarmenCore.V16.denom_difference` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `∀ (b q r u : ℝ), CarmenCore.V16.denom b q u - CarmenCore.V16.denom b r u = 2 * b ^ 2 * (r - q) * u * (1 - u)`
  - Begründung: beweist die exakte Nennerdifferenz denom b q u − denom b r u = 2b²(r−q)u(1−u), den quantitativen punkweisen Baustein der Kernvergleichs, aus dem kernel_pair_difference folgt; die globale Schranke ist nicht formalisiert.

## D025-C035 (D025)

Aussage: Asymptotische Entwicklung: Var F_R = (4/315)b⁶ + (1264/42525)b⁸ + O(b^{10}); „exakt bis zur angegebenen Ordnung".

Status NUMERICAL_ONLY, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.V16.tetra_second` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `-1 / 3 / 3 = -1 / 9`
  - Begründung: (−1/3)/3 = −1/9: b²-Koeffizient von C_{−1/3} — erklärt das Herausfallen der Terme niedriger Ordnung in der Varianz.
- `CarmenCore.V16.tetra_variance_sixth` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `(2 / √3) ^ 2 / 105 = 4 / 315`
  - Begründung: (2/√3)²/105 = 4/315: Kombination der im Text genannten Größen zum Term sechster Ordnung.

## D025-C036 (D025)

Aussage: Alternative Route zum Term sechster Ordnung: das führende richtungsabhängige Moment ist 2xyz/√3, und E x²y²z² = 1/105; das ergibt den Term sechster Ordnung.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.V16.tetra_variance_sixth` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `(2 / √3) ^ 2 / 105 = 4 / 315`
  - Begründung: beweist die numerische Kombination (2/√3)²/105 = 4/315; die Behauptungen über das führende Moment und E x²y²z² sind nicht formalisiert.

## D025-C043 (D025)

Aussage: Reguläres Tetraeder: G = (4/3)I₄ − (1/3)11ᵀ mit Spektrum (0, 4/3, 4/3, 4/3).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.V16.tetra_gram_row` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `1 + 3 * (-1 / 3) = 0`
  - Begründung: 1 + 3·(−1/3) = 0: Zeilensumme der Tetraeder-Matrix — der Vektor 1 liegt im Kern (Eigenwert 0).
- `CarmenCore.V16.tetra_gram_action` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `∀ (a b c d : ℝ), a + b + c + d = 0 → a - (b + c + d) / 3 = 4 * a / 3`
  - Begründung: a − (b+c+d)/3 = 4a/3 für a+b+c+d = 0: Wirkung mit Eigenwert 4/3 auf der Summe-null-Ebene.

## D058-C008 (D058)

Aussage: Für die Bewegungsgleichung qddot = -Kq auf P R^4 und die Energie H = (|qdot|^2 + q^T K q)/2 gilt Hdot = 0 (Energieerhaltung).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V22.mode_energy_rate` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V22/PhaseBinding`)
  - Typ: `∀ (q v k : ℝ), v * (-k * q) + k * q * v = 0`
  - Begründung: Lean beweist die skalare Auslöschung v*(-k*q) + k*q*v = 0 für beliebige reelle q, v, k - genau der Kreuzterm-Abbruch in d/dt (q^T K q)/2. Die Manuskriptaussage ist die Energieerhaltung für das vierdimensionale System mit K = alpha P_fg + delta P_h; der Lean-Satz ist nur der eindimensionale Spezialfall dieses einen Rechenschritts, nicht die Aussage selbst.

## D058-C025 (D058)

Aussage: Die integrierten Spannungen heben sich exakt auf: integral (T_r^{ij} + T_s^{ij}) d^3x = (E_r/3)·delta^{ij} - (2·E_s/3)·delta^{ij} = 0 unter E_r = 2 E_s (Laue-Kompensation im Membranmodell).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V22.stress_cancel` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V22/PhaseBinding`)
  - Typ: `∀ (Er Es : ℝ), Er = 2 * Es → Er / 3 - 2 * Es / 3 = 0`
  - Begründung: Lean beweist Er/3 - 2*Es/3 = 0 unter Er = 2*Es - den skalaren Koeffizienten-Auslöseschritt. Die Manuskriptaussage betrifft die integrierten Tensoranteile (E_r/3) delta^{ij} - (2 E_s/3) delta^{ij} = 0; die Integrale und die Herleitung von E_r = 2 E_s fehlen in Lean, daher nur ein Teil des Arguments.

## D058-C027 (D058)

Aussage: Unter E_r = 2 E_s beträgt der Strahlungsanteil zwei Drittel der gesamten Ruheenergie und der Membrananteil ein Drittel; äquivalent E_r = (2/3)·(E_r + E_s), das heißt 3·E_r = 2·(E_r + E_s).

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZ.V22.energy_fraction` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-V22/PhaseBinding`)
  - Typ: `∀ (Er Es : ℝ), Er = 2 * Es → 3 * Er = 2 * (Er + Es)`
  - Begründung: Das Manuskript behauptet bei E_r = 2 E_s den Anteil E_r = (2/3)(E_r + E_s). Der Lean-Satz beweist für alle reellen Er, Es mit Er = 2*Es die divisionsfreie Äquivalente 3*Er = 2*(Er + Es); beide Formulierungen sind über R äquivalente Umformungen derselben bedingten Identität, gleiche Stärke, keine abweichenden Objektdefinitionen (reine reelle Arithmetik). Nicht formalisiert ist lediglich die modellinterne Herleitung der Prämisse E_r = 2 E_s, die als eigene Aussage (D058-C024) geführt ist.

## D058-C035 (D058)

Aussage: Da E gegen unendlich geht an beiden Enden (R gegen 0 und R gegen unendlich) und E''(R) > 0 für R > 0, ist R_* das eindeutige globale Minimum von E.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V22.radial_gap_nonneg` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V22/PhaseBinding`)
  - Typ: `∀ (x : ℝ), 0 < x → 0 ≤ (x - 1) ^ 2 * (x + 2) / (3 * x)`
  - Begründung: Lean beweist (x-1)^2*(x+2)/(3*x) >= 0 für x > 0; zusammen mit der Faktorisierungsidentität (D058-C037) ist das die Nichtnegativität von E/E_* - 1, also E(R) >= E(R_*), ein Teil der Minimalitätsbehauptung auf einem anderen Weg als dem Konvexitätsargument des Manuskripts. Die Eindeutigkeit des Minimums fehlt in Lean.

## D058-C037 (D058)

Aussage: Faktorisierungsidentität in normierten Einheiten: E(R)/E(R_*) - 1 = (x-1)^2·(x+2)/(3·x); zusammen mit der Normierungsidentität (D058-C036) als reine reelle Identität (2/x + x^2)/3 - 1 = (x-1)^2·(x+2)/(3·x) für alle x nicht null (im Manuskript x = R/R_* > 0).

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZ.V22.radial_gap` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-V22/PhaseBinding`)
  - Typ: `∀ (x : ℝ), x ≠ 0 → (2 / x + x ^ 2) / 3 - 1 = (x - 1) ^ 2 * (x + 2) / (3 * x)`
  - Begründung: Der Lean-Satz beweist (2/x + x^2)/3 - 1 = (x-1)^2*(x+2)/(3*x) für alle reellen x ungleich null. Mit der Normierungsidentität (D058-C036, eigene Aussage) ist dies buchstabengetreu die behauptete Faktorisierung; das Manuskript benötigt nur x > 0, der Lean-Satz ist in der Voraussetzung allgemeiner, in Inhalt und Stärke identisch. Außer R und den Grundrechenarten sind keine Objekte beteiligt, deren Lean-Definitionen abweichen könnten.

## D058-C044 (D058)

Aussage: Wenn A_r fest bleibt, erfordert die Forderung R_{*,n+1} = phi·R_{*,n} die Skalierung sigma_{n+1} = phi^{-3}·sigma_n (und umgekehrt).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V22.equilibrium_scale` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V22/PhaseBinding`)
  - Typ: `∀ (B R p : ℝ), p ≠ 0 → 2 * (B / p ^ 3) * (p * R) ^ 3 = 2 * B * R ^ 3`
  - Begründung: Lean beweist 2*(B/p^3)*(p*R)^3 = 2*B*R^3 für p ungleich null - die Kubik-Homogenität, die dem Skalierungsschritt sigma zu sigma/p^3 mit R_* zu p·R_* zugrunde liegt (mit B proportional A_r, p = phi). Die Formel R_* = (A_r/(2 B_s))^{1/3}, die Äquivalenz der Skalierungsbehauptung und der Folgenkontext fehlen; daher nur ein Schritt des Arguments.

## D059-C002 (D059)

Aussage: Die Erweiterung von G unter Erhaltung der Geometrie (Einschraenkung auf 1-perp gleich G) und der Nullheit aller vier Basislabels (L_ii = 0) ist eindeutig und ergibt die Lorentzform L = G - J = (4/3)(I - J).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V19.full_extension_diagonal` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `∀ (b : ℝ), 1 + 2 * b = 0 → b = -1 / 2`
  - Begründung: Beweist nur den skalaren Aufloesungsschritt 1+2b=0 -> b=-1/2; der Vektor-/Matrixschluss auf L=G-J und die Eindeutigkeit fehlen in Lean.
- `SSZ.V19.relative_entry` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `4 / 3 - 1 / 3 = 1`
  - Begründung: Liefert die Konstante 1 = 4/3 - 1/3 = G_ii der Diagonalgleichung; die Matrixrechnung selbst fehlt.

## D059-C003 (D059)

Aussage: Ein gleich gewichtetes Nullstrommodell (vier gleich energetisch gewichtete Nullstroeme) reproduziert den isotropen Strahlungstensor diag(u,u/3,u/3,u/3); die hoeheren Richtungsmomente bleiben von kontinuierlicher Isotropie unterscheidbar.

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V19.third_norm` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `1 / 4 + 3 / 4 * (-1 / 3) ^ 3 = 2 / 9`
  - Begründung: Zahlengleichheit (1/4)(1+3*(-1/3)^3)=2/9: verifiziert einen Momentwert, der die Unterscheidbarkeit traegt; nicht die Modellidentifikation selbst.
- `SSZ.V19.fourth_norm` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `1 / 4 + 3 / 4 * (-1 / 3) ^ 4 - 1 / 5 = 8 / 135`
  - Begründung: Zahlengleichheit zum Wert 8/135; keine Aussage ueber den Strahlungstensor oder die Modellbildung.

## D059-C007 (D059)

Aussage: Unter dem Ansatz (D059-C005) erzwingt die Nullbedingung L_ii = 0 fuer alle i die Diagonalgleichung 1+2b_i = 0, also b = -1/2 komponentenweise; damit ist die Nullerweiterung eindeutig (sogar ohne vorgegebene Entkopplung) und L = G - J = (4/3)(I - J) (Anzeige in der naechsten Zeile).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V19.full_extension_diagonal` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `∀ (b : ℝ), 1 + 2 * b = 0 → b = -1 / 2`
  - Begründung: Beweist exakt den skalaren Schritt 1+2b=0 -> b=-1/2; die Schritte L_ii = 1+2b_i, der Vektorabschluss und die Formel L=(4/3)(I-J) fehlen in Lean.
- `SSZ.V19.relative_entry` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `4 / 3 - 1 / 3 = 1`
  - Begründung: Deckt den Skalarwert 1 = 4/3 - 1/3 = G_ii, der in die Diagonalgleichung eingeht; der Matrixkontext fehlt.

## D059-C011 (D059)

Aussage: Gegenmodell: Ohne Nullbedingung ist die Schar L_a = G + a P0 fuer a>0 positiv definit, fuer a=0 entartet und fuer a<0 lorentzsch; die Zyklusgeometrie allein erzwingt weder Lorentzsignatur noch Nullheit.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V19.null_coefficient` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `∀ (a : ℝ), 1 + a / 4 = 0 → a = -4`
  - Begründung: Beweist 1 + a/4 = 0 -> a = -4, d.h. welches Mitglied der Schar null-diagonal ist (L_{-4} = L) - ein impliziter Schritt des Arguments; die Vorzeichenklassifikation nach a fehlt.

## D059-C016 (D059)

Aussage: Mit eta = diag(-1,1,1,1) gilt B^T eta B = L und B B^T = diag(4, 4/3, 4/3, 4/3).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V19.null_off_diagonal` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `-1 / 3 - 1 = -4 / 3`
  - Begründung: Prueft die Koeffizientengleichheit -1/3 - 1 = -4/3, die einem Nichtdiagonaleintrag von B^T eta B = L entspricht; Instanz statt der Matrixidentitaet.

## D059-C020 (D059)

Aussage: Sind alle x_i >= 0, so ist x^T L x <= 0, und strikt negativ genau bei mindestens zwei positiven Komponenten; der positive Labelkegel ist damit nur ein Teil des Zukunftskegels.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V19.pair_cone` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → x ^ 2 + y ^ 2 - (x + y) ^ 2 ≤ 0`
  - Begründung: Beweist den Zwei-Variablen-Kern x^2 + y^2 <= (x+y)^2 fuer x,y >= 0; Spezialfall bzw. Grundungleichung - fehlen: Quantifikation ueber Vierkomponentenvektoren und die strikte Klassifikation.

## D059-C027 (D059)

Aussage: Mit der Strahlungsdruckbeziehung P = u/3 ist die Enthalpiebeziehung w = u + P = 4u/3; mathematischer Kern: die reelle Identität u + u/3 = 4u/3.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZ.V19.enthalpy` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `∀ (u : ℝ), u + u / 3 = 4 * u / 3`
  - Begründung: Lean beweist fuer alle reellen u die Identitaet u + u/3 = 4u/3; nach Substitution von P = u/3 ist das der gesamte mathematische Gehalt der Manuskriptgleichung w = u+P = 4u/3. Gleiche Staerke (allgemeine Identitaet, keine konkrete Zahlengleichheit), gleicher Inhalt, reine Real-Arithmetik.

## D059-C028 (D059)

Aussage: Der Strahlungstensor ist spurfrei: T^mu_mu = -u + 3P = 0.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V19.trace_radiation` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `∀ (u : ℝ), -u + 3 * (u / 3) = 0`
  - Begründung: Beweist die Schlussauswertung -u + 3*(u/3) = 0; fehlen in Lean: die Identifikation der gemischten Tensorspur mit -u + 3P und die Diagonalform des Tensors.

## D059-C038 (D059)

Aussage: Die Normquadrate der Abweichungen haben die Werte A_3 = 2/9 und A_4 = 8/135; die Definitionen werden laut Text aus V15 uebernommen ('wie in V15').

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V19.third_norm` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `1 / 4 + 3 / 4 * (-1 / 3) ^ 3 = 2 / 9`
  - Begründung: Zahlengleichheit (1/4)(1+3(-1/3)^3) = 2/9: prueft den Wert unter der erst zu formalisierenden Deutung von A_3; die Definition von A_3 fehlt in Lean und im Manuskripttext.
- `SSZ.V19.fourth_norm` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `1 / 4 + 3 / 4 * (-1 / 3) ^ 4 - 1 / 5 = 8 / 135`
  - Begründung: Zahlengleichheit (1/4)(1+3(1/81)) - 1/5 = 8/135: Abweichung des diskreten vierten Moments vom isotropen Wert 1/5; die Definition von A_4 fehlt.

## D059-C042 (D059)

Aussage: Aktiver Boost in x-Richtung: T'^{00} = gamma^2 (u + beta^2 P), T'^{01} = gamma^2 beta (u + P), T'^{11} = gamma^2 (P + beta^2 u), transversale Druecke unveraendert.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V19.boost_flux` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `∀ (u γ β : ℝ), γ ^ 2 * β * (u + u / 3) = 4 / 3 * u * γ ^ 2 * β`
  - Begründung: Vereinfacht nur die Flusskomponente gamma^2 beta (u + u/3) = (4/3) u gamma^2 beta; die Boosttransformation selbst und die uebrigen Komponenten fehlen.

## D059-C044 (D059)

Aussage: Fuer ein homogenes bewegtes Strahlungsvolumen V' = V/gamma ergibt sich der Strahlungsanteil des Impulses p_x = (4/3) E gamma beta / c mit E = uV.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V19.enthalpy` – **PREREQUISITE_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-V19/PhaseStress`)
  - Typ: `∀ (u : ℝ), u + u / 3 = 4 * u / 3`
  - Begründung: Die im Manuskript verwendete Vorstufe u + P = 4u/3 ist als allgemeine Identitaet kernelgeprueft; Volumenkontraktion und Impulsauswertung fehlen.

## D061-C002 (D061)

Aussage: Monom-Selektionsregel: Fuer ein reell-analytisches Potential in z, zbar ist ein Monom z^p zbar^q genau dann invariant unter der C4-Drehung z -> iz (zbar -> -i zbar), wenn p - q kongruent 0 modulo 4.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V24.quarter_invariance` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V24/DiscretePhaseResonance`)
  - Typ: `∀ (x y : ℝ), SSZ.V24.anisotropy (-y) x = SSZ.V24.anisotropy x y`
  - Begründung: Lean beweist die Vierteldrehungs-Invarianz (x,y)->(-y,x) nur fuer den konkreten quartischen Term anisotropy = Re((x+iy)^4); das Manuskript behauptet die allgemeine iff-Selektionsregel fuer alle Monome z^p zbar^q (Notwendigkeit und Hinreichung).

## D061-C006 (D061)

Aussage: Definition des gestoerten Potentials U_epsilon(Psi) = m^2 s - lambda s^2 + g s^3 + epsilon Re(Psi^4) mit s = |Psi|^2; Parameter m, lambda, g, epsilon reell (m,g > 0 laut Positivitaetssatz).

Status DEFINITION, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `SSZ.V24.anisotropy` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-V24/DiscretePhaseResonance`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 6)`
  - Begründung: Lean definiert anisotropy(x,y) = x^4 - 6x^2y^2 + y^4 = Re((x+iy)^4), also genau den quartischen Anisotropieterm von U_epsilon in Karteskoordinaten; U_epsilon als Ganzes (Massen-, Quadrat-, Kuboterm, Feldvariable Psi) ist in Lean nicht definiert.

## D061-C008 (D061)

Aussage: Positivitaetssatz: Fuer m,g > 0 und lambda* = lambda + |epsilon| < 2m*sqrt(g) gilt U_epsilon(Psi) >= s*[g(s - lambda*/(2g))^2 + m^2 - lambda*^2/(4g)] >= 0 fuer alle Psi; das Potential ist nichtnegativ.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V24.complete_square` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V24/DiscretePhaseResonance`)
  - Typ: `∀ (m l g s : ℝ), g ≠ 0 → m ^ 2 * s - l * s ^ 2 + g * s ^ 3 = s * (g * (s - l / (2 * g)) ^ 2 + (m ^ 2 - l ^ 2 / (4 * g)))`
  - Begründung: Lean beweist die Quadrat-Ergaenzung m^2 s - l s^2 + g s^3 = s(g(s - l/(2g))^2 + m^2 - l^2/(4g)) bei g ungleich 0 - den algebraischen Kern der Umformung, aber mit lambda statt lambda* und ohne die Schranke |Re Psi^4| <= s^2, ohne lambda* = lambda + |epsilon| und ohne den Positivitaetsschluss >= 0.

## D061-C010 (D061)

Aussage: Die Vierteldrehung (C4) erzeugt keine automatische kontinuierliche Symmetrie: Ein C4-invariantes Potential muss nicht U(1)-invariant sein.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V24.noncontinuous_example` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V24/DiscretePhaseResonance`)
  - Typ: `SSZ.V24.anisotropy 1 0 ≠ SSZ.V24.anisotropy (√2 / 2) (√2 / 2)`
  - Begründung: Lean zeigt an einer Instanz, dass anisotropy nicht unter Drehung um 45 Grad invariant ist (anisotropy 1 0 ungleich anisotropy (sqrt2/2) (sqrt2/2)); damit setzt die C4-Invarianz dieses Terms sich nicht zu einer kontinuierlichen Drehinvarianz fort. Das allgemeine Urteil des Manuskripts ueber Potentiale wird damit nur instanziell gestuetzt.

## D061-C013 (D061)

Aussage: Divergenzsatz: Fuer Loesungen der Feldgleichung zum Potential U_epsilon (mit dem Strom der Definition) gilt partielle_mu j^mu = -4 epsilon F^4 sin 4 th.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V24.angular_source` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V24/DiscretePhaseResonance`)
  - Typ: `∀ (x y : ℝ), -y * (4 * x ^ 3 - 12 * x * y ^ 2) + x * (-12 * x ^ 2 * y + 4 * y ^ 3) = 16 * x * y * (y ^ 2 - x ^ 2)`
  - Begründung: Lean beweist die Winkelableitung des Anisotropieterms, -y*(4x^3-12xy^2) + x*(-12x^2y+4y^3) = 16xy(y^2-x^2); mit x = F cos th, y = F sin th ist die rechte Seite -4F^4 sin4th - genau der Winkelschritt der Divergenzrechnung. Strom, Feldgleichung und die Divergenzaussage selbst fehlen in Lean.

## D061-C017 (D061)

Aussage: Fuer s > 0 gilt U_epsilon/s^2 >= m^2/s - lambda* + g s >= d = 2m*sqrt(g) - lambda* > 0 (letzteres unter lambda* < 2m*sqrt(g)).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V24.quartic_control` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V24/DiscretePhaseResonance`)
  - Typ: `∀ (m g s : ℝ), 0 ≤ m → 0 ≤ g → 2 * m * √g * s ≤ m ^ 2 + g * s ^ 2`
  - Begründung: Lean beweist 2m*sqrt(g)*s <= m^2 + g s^2 fuer m,g,s >= 0; nach Division durch s ist das exakt die mittlere AM-KM-Stufe gs + m^2/s >= 2m*sqrt(g) der Manuskriptkette. Der erste Kettenschritt (ueber |Re Psi^4| <= s^2) und der Schluss d > 0 fehlen.

## D061-C023 (D061)

Aussage: Unter Psi -> a Psi mit a = phi^n skalieren beide quartischen Terme von U_epsilon (epsilon Re Psi^4 und lambda s^2 mit s = |Psi|^2) mit demselben Faktor a^4; das relative Kopplungsverhaeltnis |epsilon|/lambda bleibt unveraendert.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V24.harmonic_scaling` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V24/DiscretePhaseResonance`)
  - Typ: `∀ (a x y : ℝ), SSZ.V24.anisotropy (a * x) (a * y) = a ^ 4 * SSZ.V24.anisotropy x y`
  - Begründung: Lean beweist die Homogenitaet anisotropy(a*x, a*y) = a^4 * anisotropy(x,y), also die a^4-Skalierung des Anisotropieterms; das Pendant fuer s^2 (ebenfalls a^4) und die Invarianz des Verhaeltnisses |epsilon|/lambda sind nicht formalisiert.

## D069-C001 (D069)

Aussage: These des Manuskripts: Die dritte relative Mode des Vierzyklus (der Alternanzkoeffizient c, orthogonal zu Konstante und beiden Grundquadraturen f, g) ist eine quadratische Funktion der beiden Grundquadraturen; Abschnitt 3 praezisiert dies fuer ein Signal y = m + af + bg ohne linearen Alternanzanteil zum Alternanzkoeffizienten (a^2 - b^2)/2 des Quadratsignals.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V18.nonlinear_detector` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m a b : ℝ), ((m + a) ^ 2 - (m + b) ^ 2 + (m - a) ^ 2 - (m - b) ^ 2) / 4 = (a ^ 2 - b ^ 2) / 2`
  - Begründung: Lean beweist die Identitaet ((m+a)^2 - (m+b)^2 + (m-a)^2 - (m-b)^2)/4 = (a^2 - b^2)/2 fuer alle reellen m, a, b, also den Kern der These in der Instanz des quadratischen Detektors. Die Objekte 'dritte relative Mode' bzw. Alternanzkoeffizient als Funktional auf Signalen sind in Lean nicht definiert, daher kein EXACT.

## D069-C003 (D069)

Aussage: Punktweise (fuer jedes j = 0..3) gelten h_j = f_j^2 - g_j^2, f_j * g_j = 0 und f_j^2 + g_j^2 = 1 (Doppelwinkel-Struktur der vier Labelwerte).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V18.quadrature_identity` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (x y : ℝ), x ^ 2 + y ^ 2 = 1 → (x ^ 2 - y ^ 2) ^ 2 + (2 * x * y) ^ 2 = 1`
  - Begründung: Lean beweist die zugehoerige Normalisierungsidentitaet (x^2 + y^2 = 1) -> ((x^2 - y^2)^2 + (2xy)^2 = 1): der Doppelwinkel bleibt auf dem Einheitskreis. Die punktweisen Identitaeten selbst, insbesondere h = f^2 - g^2 und fg = 0 an den vier Labels, sind nicht formalisiert.

## D069-C008 (D069)

Aussage: Fuer kontinuierliches theta gilt ebenfalls h = cos 2 theta; die Kurve (cos theta, sin theta, cos 2 theta) in R^3 hat intrinsisch nur einen Parameter (ist eindimensional), daher ist der lineare Spannraum von 1, f, g, h nicht die physikalische Dimension des Phasenparameters.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V18.quadrature_identity` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (x y : ℝ), x ^ 2 + y ^ 2 = 1 → (x ^ 2 - y ^ 2) ^ 2 + (2 * x * y) ^ 2 = 1`
  - Begründung: Lean beweist nur die Normalisierungsidentitaet des Doppelwinkels ((x^2-y^2)^2 + (2xy)^2 = 1 unter x^2 + y^2 = 1), die zur Kurve konsistent ist; weder die Identitaet h = cos 2 theta noch die intrinsische Parameterzahl der Kurve ist formalisiert.

## D069-C009 (D069)

Aussage: Hauptsatz der Einheit: Fuer jede reelle, phasenaufgeloeste Observable y = (y_0, y_1, y_2, y_3) existiert genau eine Zerlegung y = m*1 + a*f + b*g + c*h mit den expliziten Koeffizienten m = (y_0+y_1+y_2+y_3)/4, a = (y_0-y_2)/2, b = (y_1-y_3)/2 und c = (y_0-y_1+y_2-y_3)/4 (Existenz und Eindeutigkeit).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V18.detector_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m a b c : ℝ), (m + a + c - (m + b - c) + (m - a + c) - (m - b - c)) / 4 = c`
  - Begründung: Lean beweist c = (y_0 - y_1 + y_2 - y_3)/4 fuer die bereits zerlegte Schar y_j = m + a f_j + b g_j + c h_j (Vorzeichenmuster (m+a+c, m+b-c, m-a+c, m-b-c)) - die Konsistenz der c-Formel auf dieser Schar; nicht fuer beliebiges y und ohne Existenz- oder Eindeutigkeitsaussage.
- `SSZ.V18.first_quadrature` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m a c : ℝ), (m + a + c - (m - a + c)) / 2 = a`
  - Begründung: dieselbe Struktur fuer die a-Formel a = (y_0 - y_2)/2 auf der parametrisierten Schar.
- `SSZ.V18.second_quadrature` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m b c : ℝ), (m + b - c - (m - b - c)) / 2 = b`
  - Begründung: dieselbe Struktur fuer die b-Formel b = (y_1 - y_3)/2 auf der parametrisierten Schar.
- `SSZ.V18.mean_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m a b c : ℝ), (m + a + c + (m + b - c) + (m - a + c) + (m - b - c)) / 4 = m`
  - Begründung: dieselbe Struktur fuer die Mittelwertformel m auf der parametrisierten Schar.

## D069-C019 (D069)

Aussage: Das komponentenweise Quadrat des Signals y = m*1 + a*f + b*g hat den Alternanzkoeffizienten (a^2 - b^2)/2; die dritte Mode entsteht hier als quadratische Funktion der beiden Grundquadraturen.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V18.nonlinear_detector` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m a b : ℝ), ((m + a) ^ 2 - (m + b) ^ 2 + (m - a) ^ 2 - (m - b) ^ 2) / 4 = (a ^ 2 - b ^ 2) / 2`
  - Begründung: Lean beweist genau diese Kernidentitaet ((m+a)^2 - (m+b)^2 + (m-a)^2 - (m-b)^2)/4 = (a^2 - b^2)/2 fuer alle reellen m, a, b. Der Begriff Alternanzkoeffizient als Funktional auf dem Quadratsignal ist in Lean nicht definiert, daher kein EXACT.

## D069-C020 (D069)

Aussage: Gegenmodell: Ein quadratischer Detektor erzeugt aus einer Eingangsobservablen ohne linearen Alternanzanteil (c = 0) ein Signal mit Alternanzkoeffizienten (a^2 - b^2)/2, das fuer a^2 nicht gleich b^2 von Null verschieden ist; beobachtete Alternanz kann also ein Detektionsartefakt sein.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V18.nonlinear_detector` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m a b : ℝ), ((m + a) ^ 2 - (m + b) ^ 2 + (m - a) ^ 2 - (m - b) ^ 2) / 4 = (a ^ 2 - b ^ 2) / 2`
  - Begründung: deckt die rechnerische Kernstufe (Entstehung von (a^2 - b^2)/2 aus dem Quadrat eines c-freien Signals); die gegenmodellhafte Schlussfolgerung (Detektion ist keine neue Physik) ist nicht formalisiert.

## D069-C023 (D069)

Aussage: Gleichmaessiges Mitteln ueber N aufeinanderfolgende, phasenfolge-treue Ereignisse multipliziert den Alternanzanteil mit N^(-1) * Summe_{j=0}^{N-1} (-1)^j; dieser Faktor ist 0 fuer gerades N und vom Betrag 1/N fuer ungerades N.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V18.alternating_cancel` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (a b : ℝ), a + b + (a - b) = 2 * a`
  - Begründung: Paarweise Aufhebung (a + b) + (a - b) = 2a als elementarer Schritt der N = 2-Aufhebung; die allgemeine Paritaetssumme ueber N ist nicht formalisiert.
- `SSZ.V18.latency_sum` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m c : ℝ), m + c + (m - c) + (m + c) + (m - c) = 4 * m`
  - Begründung: die N = 4-Instanz (m+c) + (m-c) + (m+c) + (m-c) = 4m zeigt die vollstaendige Aufhebung des Alternanzanteils im Fenstermittel fuer N = 4; allgemeines N fehlt.

## D069-C026 (D069)

Aussage: Fuer positive Latenzen l_j = m + a f_j + b g_j + c h_j gilt N_eff = 4m (Gesamtzahl bzw. Summe der Latenzen) und D = 1/m (Uhrenrate als Kehrwert der mittleren Latenz). Anmerkung: D wird in diesem Manuskript nicht definiert (V17-Begriff); N_eff ist hier als Summe ueber die vier Latenzen zu lesen.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V18.latency_sum` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m c : ℝ), m + c + (m - c) + (m + c) + (m - c) = 4 * m`
  - Begründung: beweist die Summenidentitaet nur fuer die Spezialschar a = b = 0 (l_j = m + c h_j); der allgemeine Fall mit a, b fehlt, und D = 1/m ist nicht Gegenstand des Satzes.
- `SSZ.V18.alternating_cancel` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (a b : ℝ), a + b + (a - b) = 2 * a`
  - Begründung: die paarweise Aufhebung (m + c) + (m - c) = 2m ist der Elementarschritt hinter der Summenidentitaet.

## D069-C027 (D069)

Aussage: Der Core-Skalar (Uhrenrate, gebildet aus den Gesamtsegmentzahlen) haengt nur von m ab; er ist blind gegenueber den Zerlegungskoeffizienten a, b, c.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V18.latency_sum` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m c : ℝ), m + c + (m - c) + (m + c) + (m - c) = 4 * m`
  - Begründung: zeigt fuer die Spezialschar a = b = 0, dass die Summe (und damit der daraus gebildete Skalar) von c unabhaengig ist; die Unabhaengigkeit von a, b und der allgemeine Fall fehlen.

## D069-C028 (D069)

Aussage: Gegenmodell zur Kopplung: Die Latenzschar l_j = m + c h_j mit |c| < m (Positivitaet) hat dieselbe Uhrenrate wie die konstante Schar l_j = m (beide Summe 4m), aber unterschiedliche phasenaufgeloeste Latenzen fuer c ungleich 0; die Uhrenrate allein unterscheidet die Modelle nicht.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V18.latency_sum` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m c : ℝ), m + c + (m - c) + (m + c) + (m - c) = 4 * m`
  - Begründung: deckt genau die 'gleiche Uhrenrate'-Haelfte des Gegenmodells (Summe 4m unabhaengig von c) fuer diese Spezialschar; die Verschiedenheit der phasenaufgeloesten Latenzen und der Begriff Uhrenrate sind nicht formalisiert.

## D069-C031 (D069)

Aussage: Nicht-Identifizierbarkeit: Ein Modell mit c = 0 und eines mit c ungleich 0 sind mit denselben Gesamtsegmentzahlen (Summe der Latenzen) vereinbar; die Gesamtsegmentzahlen legen c nicht fest.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V18.latency_sum` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m c : ℝ), m + c + (m - c) + (m + c) + (m - c) = 4 * m`
  - Begründung: deckt die tragende Summeninvarianz fuer die h-Schar; die allgemeine Aussage ueber beliebige (a, b, c)-Modelle und der Begriff Gesamtsegmentzahlen sind nicht formalisiert.

## D069-C033 (D069)

Aussage: Die Python/SymPy-Suite des Pakets kontrolliert sieben Prüfgruppen, darunter 200 rationale Detektorinversionen, 64 Fensterlaengen und 100 positive Latenzgegenmodelle (numerische Konsistenzkontrollen, keine formalen Beweise).

Status NUMERICAL_ONLY, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V18.detector_inverse` – **STRONGER** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m a b c : ℝ), (m + a + c - (m + b - c) + (m - a + c) - (m - b - c)) / 4 = c`
  - Begründung: Lean beweist die c-Inversionsidentitaet fuer alle reellen m, a, b, c; die 200 rationalen Stichproben der Suite sind Spezialfaelle davon.
- `SSZ.V18.first_quadrature` – **STRONGER** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m a c : ℝ), (m + a + c - (m - a + c)) / 2 = a`
  - Begründung: dito: die a-Formel gilt in Lean fuer alle reellen Parameter, nicht nur fuer rationale Stichproben.
- `SSZ.V18.second_quadrature` – **STRONGER** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m b c : ℝ), (m + b - c - (m - b - c)) / 2 = b`
  - Begründung: dito: die b-Formel gilt in Lean fuer alle reellen Parameter.
- `SSZ.V18.mean_inverse` – **STRONGER** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m a b c : ℝ), (m + a + c + (m + b - c) + (m - a + c) + (m - b - c)) / 4 = m`
  - Begründung: dito: die Mittelwertformel gilt in Lean fuer alle reellen Parameter.
- `SSZ.V18.latency_sum` – **STRONGER** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (m c : ℝ), m + c + (m - c) + (m + c) + (m - c) = 4 * m`
  - Begründung: deckt die Summenidentitaet der Latenzgegenmodellgruppe fuer alle reellen m, c; die 100 Instanzen mit Positivitaetsbedingung sind Spezialfaelle, die Identitaet gilt sogar ohne Positivitaet.
- `SSZ.V18.alternating_cancel` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V18/AlternatingMode`)
  - Typ: `∀ (a b : ℝ), a + b + (a - b) = 2 * a`
  - Begründung: nur der Paar-Aufhebungsschritt; die fuer die 64 Fensterlaengen relevante allgemeine Paritaetssumme ist nicht formalisiert.

## D074-C003 (D074)

Aussage: Fuer alle x in R^4 mit x_i>=0 gilt 0<=x^TGx=(4/3)Summe x_i^2-(1/3)s^2<=s^2 (untere und obere Kontrastschranke samt Mitteldarstellung).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV20.positive_contrast` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V20/CausalPhase`)
  - Typ: `∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a * a + b * b + c * c + d * d ≤ (a + b + c + d) ^ 2`
  - Begründung: positive_contrast beweist a^2+b^2+c^2+d^2<=(a+b+c+d)^2 fuer nichtnegative reelle Zahlen; mit der im Manuskript angegebenen Mitteldarstellung ist das genau die obere Schranke x^TGx<=s^2. Die untere Schranke 0<=x^TGx und die Mittelgleichheit fehlen in Lean; der Lean-Satz deckt nur einen Bestandteil der Doppelungleichung.

## D074-C005 (D074)

Aussage: Algebraische Identitaet s^2-Summe_i x_i^2=2*Summe_{i<j}x_ix_j (als Begruendung der Gleichheitsfaelle angegeben).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZV20.contrast_identity` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-V20/CausalPhase`)
  - Typ: `∀ (a b c d : ℝ),
  4 / 3 * (a * a + b * b + c * c + d * d) - 4 / 3 * (a + b + c + d) ^ 2 =
    -(8 / 3) * (a * b + a * c + a * d + b * c + b * d + c * d)`
  - Begründung: Der Lean-Satz (4/3)*(a^2+b^2+c^2+d^2)-(4/3)*(a+b+c+d)^2=-(8/3)*(ab+ac+ad+bc+bd+cd) ist mit -3/4 multipliziert und umgeformt exakt die Manuskriptidentitaet s^2-Summe x_i^2=2*Summe_{i<j}x_ix_j; gleiche Staerke (unbedingte Identitaet ueber R), gleicher Inhalt, dieselben Objekte (s=a+b+c+d, Paarsumme). Kernel-geprueft im strikten Replay.

## D074-C009 (D074)

Aussage: Zusaetzliche Saettigungsforderung Q_alpha=0 auf reinen Labels (nur eine Komponente ungleich 0) waehlt alpha=1 als einzigen Wert.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV20.sharp_selector` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V20/CausalPhase`)
  - Typ: `∀ (α : ℝ), 1 - α = 0 → α = 1`
  - Begründung: sharp_selector beweist nur den trivialen Schluss (1-alpha=0) impliziert alpha=1 - den Kern der Saettigungsbedingung; die Auswertung der Saettigung auf reinen Labels und die Eindeutigkeitsaussage im Kegelkontext fehlen.
- `SSZV20.pure_null` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V20/CausalPhase`)
  - Typ: `∀ (a : ℝ), 4 / 3 * a ^ 2 - 4 / 3 * a ^ 2 = 0`
  - Begründung: pure_null ((4/3)a^2-(4/3)a^2=0) ist die entfaltete Instanz Q_1=0 auf einem reinen Label (Summe x_i^2=s^2=a^2) und belegt den Saettigungswert, nicht den Auswahlsatz.

## D074-C010 (D074)

Aussage: Fuer den ausgewaehlten Wert alpha=1 gilt Q_1=-(8/3)*Summe_{i<j}x_ix_j.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZV20.contrast_identity` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-V20/CausalPhase`)
  - Typ: `∀ (a b c d : ℝ),
  4 / 3 * (a * a + b * b + c * c + d * d) - 4 / 3 * (a + b + c + d) ^ 2 =
    -(8 / 3) * (a * b + a * c + a * d + b * c + b * d + c * d)`
  - Begründung: Mit Q_1=x^TGx-s^2 (Manuskriptdefinition) und x^TGx=(4/3)Summe x_i^2-(1/3)s^2 (Zeile 18) ist Q_1=(4/3)Summe x_i^2-(4/3)s^2 - genau die linke Seite des Lean-Satzes; die behauptete Gleichung Q_1=-(8/3)Summe_{i<j}x_ix_j ist inhaltlich derselbe, gleich starke Satz (gueltig fuer alle reellen Komponenten, also mindestens so stark wie die Manuskriptfassung). Kernel-geprueft.

## D074-C018 (D074)

Aussage: Der positive Labelkegel {x_i>=0} ist echte Teilmenge des vollen Zukunftskegels {s>=|r|}.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV20.positive_contrast` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-V20/CausalPhase`)
  - Typ: `∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a * a + b * b + c * c + d * d ≤ (a + b + c + d) ^ 2`
  - Begründung: Der Lean-Satz beweist die Kernungleichung Summe x_i^2<=s^2, aus der nach Entfalten der Manuskriptdefinitionen (|r|^2=x^TGx=(4/3)Summe x_i^2-(1/3)s^2) die Inklusion folgt; Kegel, B-Zerlegung und |r| kommen in Lean nicht vor, die geometrische Aussage selbst wird nicht beweist - daher nur eine schwaechere Folgerung.

## D074-C023 (D074)

Aussage: Fuer die goldene Entfaltung U=phi*A gilt U^T L U = phi^2 * L und U^4 = phi^4 * I.

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV20.conformal_scale` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V20/CausalPhase`)
  - Typ: `∀ (r s q : ℝ), r ^ 2 * q - r ^ 2 * s ^ 2 = r ^ 2 * (q - s ^ 2)`
  - Begründung: conformal_scale (r^2*q-r^2*s^2=r^2*(q-s^2)) ist der Skalarschritt der Konformitaet (Q(rx)=r^2*Q(x)), der der Formel U^T L U = phi^2 L zugrunde liegt; Matrizen U,L, der goldene Schnitt phi und U^4=phi^4*I fehlen in Lean.

## D074-C024 (D074)

Aussage: Folgerung: U erhaelt Nullheit und Kegel, nicht aber das normierte Intervall (s=1-Querschnitt).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV20.conformal_scale` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V20/CausalPhase`)
  - Typ: `∀ (r s q : ℝ), r ^ 2 * q - r ^ 2 * s ^ 2 = r ^ 2 * (q - s ^ 2)`
  - Begründung: Der Skalarsatz belegt nur den Faktorisierungsschritt, der einer Erhaltungsaussage ueber Matrizen zugrunde laege; die Erhaltung selbst und die Intervall-Nichterhaltung fehlen.

## D074-C034 (D074)

Aussage: No-Go: Vierimpulserhaltung (Delta p=0) erzwingt bei festem Nullrahmen Delta w=0.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV20.fixed_basis_no_exchange` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V20/CausalPhase`)
  - Typ: `∀ {V : Type u_1} [AddGroup V] (K : V → V), Function.Injective K → ∀ (x y : V), K x = K y → x = y`
  - Begründung: Der Lean-Satz ist der abstrakte Injektivitaetsschluss (K x = K y impliziert x = y) - genau der Kuerzungsschritt des No-Gos; Vierimpuls, Nullrahmen-Matrix und Erhaltungspraemissen fehlen in Lean.

## D074-C044 (D074)

Aussage: Bleiben alle vier Gewichte ueberall und jederzeit gleich u/4, so folgt aus der Invertierbarkeit von K sogar partial_t u=0 und grad u=0.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV20.fixed_basis_no_exchange` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V20/CausalPhase`)
  - Typ: `∀ {V : Type u_1} [AddGroup V] (K : V → V), Function.Injective K → ∀ (x y : V), K x = K y → x = y`
  - Begründung: Der abstrakte Injektivitaetsschluss entspricht dem Kuerzungsschritt vier unabhaengige Gleichungen erzwingen die triviale Loesung; die Transportgleichung, die Vektornotation und u fehlen in Lean.

## D074-C056 (D074)

Aussage: Unter der zusaetzlichen (bedingten) Identifikation a(t_n)=R_n/R_0=phi^n gilt u_{n+1}/u_n=phi^{-4}, E_{n+1}/E_n=phi^{-1} mit E_n=u_n V_0 a(t_n)^3.

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV20.radiation_step` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V20/CausalPhase`)
  - Typ: `∀ (φ a : ℝ), φ ≠ 0 → a ≠ 0 → 1 / (φ * a) ^ 4 = 1 / φ ^ 4 * (1 / a ^ 4)`
  - Begründung: radiation_step (1/(phi*a)^4 = (1/phi^4)*(1/a^4)) ist exakt der Skalierungsschritt von a_{n+1}=phi*a_n zu u_{n+1}=phi^{-4}u_n; die bedingte Identifikation, die Definition E_n=u_n V_0 a_n^3 und die Verhaeltnisformulierung fehlen in Lean.

## D074-C057 (D074)

Aussage: Ein vollstaendiger Phasenzyklus (vier Schritte) liefert u_{n+4}/u_n=phi^{-16}.

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZV20.radiation_step` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V20/CausalPhase`)
  - Typ: `∀ (φ a : ℝ), φ ≠ 0 → a ≠ 0 → 1 / (φ * a) ^ 4 = 1 / φ ^ 4 * (1 / a ^ 4)`
  - Begründung: Der Lean-Satz liefert nur den Einzelschritt (phi*a)^{-4}=phi^{-4}a^{-4}; die vierfache Zusammensetzung zu phi^{-16} und der Phasenzyklus-Rahmen sind nicht formalisiert.

## D077-C001 (D077)

Aussage: Rekapitulation des V14-Stands: Die Karte der kollinearen Boostparameter (Cayley-/Smith-Chart-Karte) ist bijektiv, sofern das Vorzeichen erhalten bleibt.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_inverse_ratio` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartInverse (CarmenCore.chartRatio b) = b`
  - Begründung: chartInverse(chartRatio b)=b fuer |b|<1: eine Richtung der Bijektion der Cayley-Karte.
- `CarmenCore.chart_ratio_inverse` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (r : ℝ), 0 < r → CarmenCore.chartRatio (CarmenCore.chartInverse r) = r`
  - Begründung: chartRatio(chartInverse r)=r fuer r>0: Rueckrichtung der Bijektion.
- `CarmenCore.chart_measured_inverse` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (p m : ℝ), 0 < p → 0 < m → CarmenCore.chartInverse (p / m) = (p - m) / (p + m)`
  - Begründung: chartInverse(p/m)=(p-m)/(p+m) fuer 0<p,0<m: das Vorzeichen wird aus p-m rekonstruiert, "sofern das Vorzeichen erhalten bleibt".

## D077-C003 (D077)

Aussage: Zielbehauptung des Kapitels: Es existiert eine konsistente (gruppenkompatible) und invertierbare Transformation zusaetzlicher Richtungsinformation in drei Raumdimensionen, einschliesslich nichtkollinearer Boosts und Wigner-Rotation.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_weighted_roundtrip` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (R : δ → α),
  Function.LeftInverse R T → ∀ (f : α → ℝ), CarmenCore.v15Weighted w (R ∘ T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: Roundtrip-Invarianz des endlichen gewichteten Transports: diskretes Analogon der Invertierbarkeit.
- `CarmenCore.v15_label_roundtrip` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} (p : ι → α) (T : α → δ) (R : δ → α),
  Function.LeftInverse R T → R ∘ T ∘ p = p`
  - Begründung: Label-Roundtrip: diskretes Analogon der Labeltreue.
- `CarmenCore.v15_weighted_mass` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ),
  (CarmenCore.v15Weighted w (T ∘ p) fun x => 1) = CarmenCore.v15Weighted w p fun x => 1`
  - Begründung: Gesamtgewicht bleibt erhalten: diskretes Analogon der Massetreue.
- `CarmenCore.v15_cocycle` – **STRONGER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {G : Type u_1} [inst : Group G] (L2 L1 B0 B1 B2 : G), B2⁻¹ * L2 * B1 * (B1⁻¹ * L1 * B0) = B2⁻¹ * (L2 * L1) * B0`
  - Begründung: Das abstrakte Kokyklusgesetz gilt in Lean fuer beliebige Gruppenelemente in beliebiger Gruppe und deckt daher die Kompositionskonsistenz als Instanz; die Objekte W und B(u) sind aber nicht formalisiert.

## D077-C005 (D077)

Aussage: Definitionen gemaess V14: I(beta)=artanh(beta)/beta mit I(0)=1, eta=beta*I(beta), r=e^eta, R=r^2 fuer |beta|<1.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chartIsotropic` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 207)`
  - Begründung: def chartIsotropic b = if b=0 then 1 else chartEta b / b mit chartEta b = (log(1+b)-log(1-b))/2 = artanh beta: dasselbe Objekt I(beta) auf dieselbe Weise definiert.
- `CarmenCore.chartEta` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 206)`
  - Begründung: def chartEta b = (log(1+b)-log(1-b))/2: exakt artanh beta.
- `CarmenCore.chartIsotropic.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), CarmenCore.chartIsotropic b = if b = 0 then 1 else CarmenCore.chartEta b / b`
  - Begründung: Unfaltung der Definition von I; gleicher Inhalt.
- `CarmenCore.chartEta.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), CarmenCore.chartEta b = (Real.log (1 + b) - Real.log (1 - b)) / 2`
  - Begründung: Unfaltung der Definition von artanh; gleicher Inhalt.
- `CarmenCore.chart_isotropic_zero` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `CarmenCore.chartIsotropic 0 = 1`
  - Begründung: chartIsotropic 0 = 1, d.h. I(0)=1.
- `CarmenCore.chart_beta_isotropic` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), b * CarmenCore.chartIsotropic b = CarmenCore.chartEta b`
  - Begründung: b*chartIsotropic b = chartEta b, d.h. eta = beta*I(beta).
- `CarmenCore.chart_eta_exp_ratio` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → Real.exp (2 * CarmenCore.chartEta b) = CarmenCore.chartRatio b`
  - Begründung: exp(2*chartEta b) = chartRatio b fuer |b|<1, also R=e^{2eta} mit chartRatio als R; r=e^eta und R=r^2 einzeln sind nicht benannt.

## D077-C007 (D077)

Aussage: Definition der passiven kollinearen Boostmatrix mit Eintraegen cosh(beta*I) bzw. sinh(beta*I), wirkend auf (x^0, x).

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.v15Boost` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 41)`
  - Begründung: def v15Boost g s t x = (g*t - s*x, g*x - s*t): dieselbe Boostmatrix auf der (x0,x)-Ebene, g=cosh(beta*I), s=sinh(beta*I).
- `CarmenCore.v15Boost.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ), CarmenCore.v15Boost g s t x = (g * t - s * x, g * x - s * t)`
  - Begründung: Unfaltung der Definition; gleicher Inhalt.

## D077-C008 (D077)

Aussage: In Lichtkegelkoordinaten x±=x0±x wirkt die kollineare Boostmatrix als Skalierung x+'=r^{-1}x+, x-'=r x-, und das Produkt x+x- (das Minkowski-Intervall) bleibt erhalten.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_boost_null` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ),
  CarmenCore.v15Null (CarmenCore.v15Boost g s t x).1 (CarmenCore.v15Boost g s t x).2 =
    ((g - s) * (t + x), (g + s) * (t - x))`
  - Begründung: v15Null(v15Boost g s t x) = ((g-s)(t+x),(g+s)(t-x)): die Boostwirkung auf Lichtkegelkoordinaten ist Skalierung mit (g-s) bzw. (g+s); die Identifikation r=e^eta=g+s bei g=cosh, s=sinh ist nicht formalisiert.
- `CarmenCore.v15_boost_factors` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s : ℝ), g ^ 2 - s ^ 2 = 1 → (g - s) * (g + s) = 1`
  - Begründung: g^2-s^2=1 -> (g-s)*(g+s)=1: Produkterhaltung der Faktoren.
- `CarmenCore.v15_scale_interval` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (r : ℝ), r ≠ 0 → ∀ (z : ℝ × ℝ), (CarmenCore.v15Scale r z).1 * (CarmenCore.v15Scale r z).2 = z.1 * z.2`
  - Begründung: Produkterhaltung (a/r)*(r*b)=a*b fuer die Skalierungsabbildung v15Scale.
- `CarmenCore.v15_null_interval` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (t x : ℝ), (CarmenCore.v15Null t x).1 * (CarmenCore.v15Null t x).2 = t ^ 2 - x ^ 2`
  - Begründung: (t+x)(t-x)=t^2-x^2: das Lichtkegelprodukt ist das Intervall.
- `CarmenCore.v15Null.eq_1` – **NOTATION_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (t x : ℝ), CarmenCore.v15Null t x = (t + x, t - x)`
  - Begründung: Unfaltung der Lichtkegelkoordinate (t+x, t-x).
- `CarmenCore.v15Scale.eq_1` – **NOTATION_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (r : ℝ) (z : ℝ × ℝ), CarmenCore.v15Scale r z = (z.1 / r, r * z.2)`
  - Begründung: Unfaltung der Skalierung (z.1/r, r*z.2).

## D077-C009 (D077)

Aussage: Die inverse Karte ist x0=(x+ + x-)/2, x=(x+ - x-)/2; die Ruecktransformation der Lichtkegelskalierung verwendet r^{-1} und invertiert die Vorwaertstransformation exakt.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.v15Cartesian.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (p m : ℝ), CarmenCore.v15Cartesian p m = ((p + m) / 2, (p - m) / 2)`
  - Begründung: v15Cartesian p m = ((p+m)/2, (p-m)/2): exakt die behauptete inverse Karte.
- `CarmenCore.v15_null_inverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (t x : ℝ), CarmenCore.v15Cartesian (CarmenCore.v15Null t x).1 (CarmenCore.v15Null t x).2 = (t, x)`
  - Begründung: v15Cartesian(v15Null t x) = (t,x): Ruecktransformation der Lichtkegelkoordinaten.
- `CarmenCore.v15_cartesian_inverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (p m : ℝ), CarmenCore.v15Null (CarmenCore.v15Cartesian p m).1 (CarmenCore.v15Cartesian p m).2 = (p, m)`
  - Begründung: v15Null(v15Cartesian p m) = (p,m): die andere Richtung der Inversion.
- `CarmenCore.v15_scale_inverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (r : ℝ), r ≠ 0 → ∀ (z : ℝ × ℝ), CarmenCore.v15Scale r⁻¹ (CarmenCore.v15Scale r z) = z`
  - Begründung: v15Scale r^{-1} (v15Scale r z) = z fuer r ungleich 0: die Ruecktransformation verwendet r^{-1}.
- `CarmenCore.v15Scale.eq_1` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (r : ℝ) (z : ℝ × ℝ), CarmenCore.v15Scale r z = (z.1 / r, r * z.2)`
  - Begründung: Unfaltung der Skalierung (z.1/r, r*z.2), auf die sich die Ruecktransformation bezieht.

## D077-C010 (D077)

Aussage: Die beiden Lichtkegelfaktoren multiplizieren sich bei der Zusammensetzung kollinearer Boosts (r-Gesetz der Komposition: r_gesamt = r1*r2).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.v15_scale_comp` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (r s : ℝ) (z : ℝ × ℝ), CarmenCore.v15Scale r (CarmenCore.v15Scale s z) = CarmenCore.v15Scale (r * s) z`
  - Begründung: v15Scale r (v15Scale s z) = v15Scale (r*s) z: exakt die behauptete Faktormultiplikation bei Komposition.
- `CarmenCore.v15_boost_comp` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s a b t x : ℝ),
  CarmenCore.v15Boost g s (CarmenCore.v15Boost a b t x).1 (CarmenCore.v15Boost a b t x).2 =
    CarmenCore.v15Boost (g * a + s * b) (g * b + s * a) t x`
  - Begründung: Kompositionsgesetz der Boostparameter v15Boost g s nach v15Boost a b = v15Boost (g*a+s*b) (g*b+s*a), aus dem sich die Faktormultiplikation der r-Werte ergibt; die Identifikation mit e^eta fehlt.

## D077-C011 (D077)

Aussage: Wegen R=e^{2eta} und beta=(R-1)/(R+1) ist die Cayley-Karte auf dem reellen Durchmesser des Smith-Charts exakt (beta und R entsprechen sich ueber eta bijektiv).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_eta_exp_ratio` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → Real.exp (2 * CarmenCore.chartEta b) = CarmenCore.chartRatio b`
  - Begründung: exp(2*chartEta b)=chartRatio b fuer |b|<1: R=e^{2eta}.
- `CarmenCore.chart_inverse_ratio` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartInverse (CarmenCore.chartRatio b) = b`
  - Begründung: chartInverse(chartRatio b)=b fuer |b|<1: beta=(R-1)/(R+1).
- `CarmenCore.chart_ratio_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (r : ℝ), 0 < r → CarmenCore.chartRatio (CarmenCore.chartInverse r) = r`
  - Begründung: chartRatio(chartInverse r)=r fuer r>0: Rueckrichtung der Bijektion.
- `CarmenCore.chartRatio.eq_1` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), CarmenCore.chartRatio b = (1 + b) / (1 - b)`
  - Begründung: Unfaltung R=(1+beta)/(1-beta).
- `CarmenCore.chartInverse` – **PART** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 11)`
  - Begründung: Definition chartInverse r=(r-1)/(r+1) aus der Quelldatei; deckt die (R-1)/(R+1)-Formel als Objekt.

## D077-C013 (D077)

Aussage: Aus der geraden Funktion I allein folgt nur |beta|; das Vorzeichen von beta ist aus I nicht rekonstruierbar.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_isotropic_noninjective` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `¬Function.Injective CarmenCore.chartIsotropic`
  - Begründung: nicht Injective chartIsotropic: I bestimmt beta nicht eindeutig; dass |beta| wiederherstellbar ist, fehlt in Lean.
- `CarmenCore.chart_isotropic_reverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), CarmenCore.chartIsotropic (-b) = CarmenCore.chartIsotropic b`
  - Begründung: chartIsotropic(-b)=chartIsotropic b: die Evenheit von I als Kern der Behauptung.
- `CarmenCore.chart_even_noninjective` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `¬Function.Injective CarmenCore.chartEven`
  - Begründung: Nichtinjektivitaet des geraden Bestandteils chartEven: dasselbe Phaenomen auf der Ableitungsebene.

## D077-C015 (D077)

Aussage: Definition des aktiven kanonischen Boosts B(u) als 4x4-Blockmatrix mit Zeitzeile (g, z^T), Zeitspalte z und raeumlichem Block I_3 + z z^T/(1+g).

Status DEFINITION, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15Boost.eq_1` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ), CarmenCore.v15Boost g s t x = (g * t - s * x, g * x - s * t)`
  - Begründung: v15Boost g s t x=(g*t-s*x, g*x-s*t) ist der kollineare Schnitt derselben Boostmatrix (Richtung z, Geschwindigkeit |beta|); die 4x4-Blockdefinition mit I_3+zz^T/(1+g) fehlt.

## D077-C016 (D077)

Aussage: Parametrisierung: z=g*beta, g=cosh(eta0), eta0=|beta|*I(|beta|); bei beta=0 ist B=I4; der inverse Boost ist der passive Boost mit derselben Geschwindigkeit; die Einheitsrichtung beta-hat bestimmt zusammen mit der Rapiditaet den Boost vollstaendig (Injektivitaet der Parametrisierung).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_boost_inverse` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ),
  g ^ 2 - s ^ 2 = 1 →
    CarmenCore.v15Boost g (-s) (CarmenCore.v15Boost g s t x).1 (CarmenCore.v15Boost g s t x).2 = (t, x)`
  - Begründung: v15Boost g (-s) nach v15Boost g s ergibt (t,x): der inverse Boost hat umgekehrtes Vorzeichen; nur im 1+1-Schnitt, nicht fuer B(u) in 4D.
- `CarmenCore.chart_beta_isotropic` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), b * CarmenCore.chartIsotropic b = CarmenCore.chartEta b`
  - Begründung: b*chartIsotropic b = chartEta b: eta=beta*I(beta), hier mit |beta| zu lesen.
- `CarmenCore.chart_isotropic_noninjective` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `¬Function.Injective CarmenCore.chartIsotropic`
  - Begründung: I allein ist nicht injektiv: die negative Haelfte der Vollstaendigkeitsaussage (Richtung ist noetig).

## D077-C017 (D077)

Aussage: Lorentzeigenschaft: Fuer u=(g,z) mit g>0 und g^2-z^2=1 gilt B(u)^T J4 B(u)=J4, det B=1, B e0=u und B^{-1}=J4 B^T J4; der Boost ist invertierbar und liegt in SO+(1,3).

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_boost_interval` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ),
  g ^ 2 - s ^ 2 = 1 → (CarmenCore.v15Boost g s t x).1 ^ 2 - (CarmenCore.v15Boost g s t x).2 ^ 2 = t ^ 2 - x ^ 2`
  - Begründung: g^2-s^2=1 -> Intervallerhaltung unter v15Boost: die kollineare Instanz von B^T J B = J.
- `CarmenCore.v15_boost_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ),
  g ^ 2 - s ^ 2 = 1 →
    CarmenCore.v15Boost g (-s) (CarmenCore.v15Boost g s t x).1 (CarmenCore.v15Boost g s t x).2 = (t, x)`
  - Begründung: Inversion des Boosts im 1+1-Schnitt: Instanz von B^{-1}=J B^T J.
- `CarmenCore.v15_boost_factors` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s : ℝ), g ^ 2 - s ^ 2 = 1 → (g - s) * (g + s) = 1`
  - Begründung: (g-s)(g+s)=1 unter g^2-s^2=1: Normierungsbaustein der Lorentzeigenschaft.

## D077-C019 (D077)

Aussage: W(L,u) fixiert e0 (W(L,u) e0 = e0) und hat daher die Blockform diag(1,Q) mit Q in SO(3). Argument: erste Spalte e0; Orthogonalitaet liefert die erste Zeile; der Restblock ist orthogonal mit Determinante eins.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_rotation_norm` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (a b x y : ℝ), a ^ 2 + b ^ 2 = 1 → (a * x - b * y) ^ 2 + (b * x + a * y) ^ 2 = x ^ 2 + y ^ 2`
  - Begründung: Normerhaltung der 2D-Rotationsalgebra (a^2+b^2=1): Baustein der Q-in-SO(3)-Eigenschaft.
- `CarmenCore.v15_rotation_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (a b x y : ℝ),
  a ^ 2 + b ^ 2 = 1 → a * (a * x - b * y) + b * (b * x + a * y) = x ∧ -b * (a * x - b * y) + a * (b * x + a * y) = y`
  - Begründung: Inversion der 2D-Rotationsalgebra: Baustein fuer Q^{-1}=Q^T.

## D077-C021 (D077)

Aussage: Kokyklusgesetz W(L2,L1u) W(L1,u) = W(L2L1,u), hergeleitet durch Einfuegen von B(L1u) B(L1u)^{-1}.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_cocycle` – **STRONGER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {G : Type u_1} [inst : Group G] (L2 L1 B0 B1 B2 : G), B2⁻¹ * L2 * B1 * (B1⁻¹ * L1 * B0) = B2⁻¹ * (L2 * L1) * B0`
  - Begründung: Die Gruppenidentitaet (B2^{-1}*L2*B1)*(B1^{-1}*L1*B0) = B2^{-1}*(L2*L1)*B0 ist in Lean fuer beliebige Elemente einer beliebigen Gruppe kernelgeprueft bewiesen; die Manuskriptgleichung ist die Instanz B_i=B(L_i u) in SO+(1,3). Nicht EXACT, weil W und B(u) in Lean fehlen und die Instanziierung nicht ausgefuehrt ist.

## D077-C023 (D077)

Aussage: Rationales Beispiel: aktiver x-Boost beta1=3/5 (g1=5/4, z1=3/4), darauf y-Boost beta2=5/13 (g2=13/12, z2=5/12); fuer L=B2B1 gilt Le0=(65/48, 3/4, 25/48, 0)^T und W(L,e0) ist die Rotation mit Eintraegen 112/113 und -15/113; die Rotation ist nichttrivial (112^2+15^2=113^2); die umgekehrte Reihenfolge liefert eine andere Lorentztransformation.

Status NUMERICAL_ONLY, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_wigner_example_unit` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `112 ^ 2 / 113 ^ 2 + 15 ^ 2 / 113 ^ 2 = 1`
  - Begründung: 112^2/113^2 + 15^2/113^2 = 1: die Einheitsrelation des Beispiels als Zahlengleichheit.
- `CarmenCore.v15_wigner_example_nontrivial` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `15 / 113 ≠ 0`
  - Begründung: 15/113 ungleich 0: die Nichttrivialitaet der Beispielrotation.
- `CarmenCore.v15_rotation_norm` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (a b x y : ℝ), a ^ 2 + b ^ 2 = 1 → (a * x - b * y) ^ 2 + (b * x + a * y) ^ 2 = x ^ 2 + y ^ 2`
  - Begründung: Normerhaltung der 2D-Rotationsalgebra, die dem Beispiel zugrunde liegt.

## D077-C025 (D077)

Aussage: Definition des Transports T_L(X,u,mu) = (LX, Lu, L_*mu) mit Bildmass (L_*mu)(A) = mu(L^{-1}A).

Status DEFINITION, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_weighted_pullback` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (f : δ → ℝ),
  CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p (f ∘ T)`
  - Begründung: v15Weighted w (T∘p) f = v15Weighted w p (f∘T): das diskrete Analogon des Bildmass-/Pullback-Transports fuer endliche gewichtete Profile.

## D077-C026 (D077)

Aussage: L bildet S_u bijektiv auf S_{Lu} ab, und fuer jede messbare integrierbare Testfunktion f gilt das Bildmassgesetz: Integral ueber S_{Lu} von f d(L_*mu) = Integral ueber S_u von f(Ln) dmu.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_weighted_pullback` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (f : δ → ℝ),
  CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p (f ∘ T)`
  - Begründung: diskrete Version der Transformationsformel fuer endliche gewichtete Summen.
- `CarmenCore.v15_weighted_mass` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ),
  (CarmenCore.v15Weighted w (T ∘ p) fun x => 1) = CarmenCore.v15Weighted w p fun x => 1`
  - Begründung: Gesamtgewicht bleibt unter dem Transport erhalten: diskretes Analogon von mu(S_u)=1.

## D077-C027 (D077)

Aussage: T_{L2} T_{L1} = T_{L2L1} und T_L^{-1} = T_{L^{-1}}; angegebene Beweisbasis: Assoziativitaet der Komposition und Bijektivitaet von L.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_weighted_roundtrip` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (R : δ → α),
  Function.LeftInverse R T → ∀ (f : α → ℝ), CarmenCore.v15Weighted w (R ∘ T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: Roundtrip-Invarianz im endlichen Fall: die Beobachtbare nach Ruecktransport hat denselben Wert wie vor dem Transport.
- `CarmenCore.v15_label_roundtrip` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} (p : ι → α) (T : α → δ) (R : δ → α),
  Function.LeftInverse R T → R ∘ T ∘ p = p`
  - Begründung: Punkte kehren unter R nach T zurueck (Linksinverse): Baustein der Invertierbarkeit.
- `CarmenCore.v15_weighted_mass` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ),
  (CarmenCore.v15Weighted w (T ∘ p) fun x => 1) = CarmenCore.v15Weighted w p fun x => 1`
  - Begründung: Gesamtgewicht erhalten: Massetreue des endlichen Transports.

## D077-C028 (D077)

Aussage: Ein beschriftetes endliches Profil {(w_j, n_j)} wird labelgetreu transportiert (n'_j = L n_j, w'_j = w_j). Bei unbeschrifteten Massen sind vor dem Transport verworfene Labels nicht rekonstruierbar; der Transport erhaelt das eingespeiste Profil, erzeugt aber keine verlorenen Korrelationen neu.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_label_roundtrip` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} (p : ι → α) (T : α → δ) (R : δ → α),
  Function.LeftInverse R T → R ∘ T ∘ p = p`
  - Begründung: Label-Roundtrip unter einer Linksinversen: die formale Fassung der Labeltreue im endlichen Fall.
- `CarmenCore.v15_weighted_roundtrip` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (R : δ → α),
  Function.LeftInverse R T → ∀ (f : α → ℝ), CarmenCore.v15Weighted w (R ∘ T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: Beobachtbare/Gewichte sind nach dem Roundtrip unverändert.
- `CarmenCore.v15_weighted_mass` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ),
  (CarmenCore.v15Weighted w (T ∘ p) fun x => 1) = CarmenCore.v15Weighted w p fun x => 1`
  - Begründung: Gesamtgewicht bleibt erhalten (w'_j = w_j auf Gesamtebene).

## D077-C034 (D077)

Aussage: Die geometrische Reihe konvergiert fuer |t|<1 gleichmaessig in n; insbesondere ist I_mu relational invariant: I_{L_*mu}(t, Le) = I_mu(t,e).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_weighted_invariant` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → α) (f : α → ℝ),
  (∀ (x : α), f (T x) = f x) → CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: diskretes Analogon: eine unter dem gemeinsamen Transport invariante Beobachtbare hat in endlichen gewichteten Summen denselben Wert vor und nach dem Transport.

## D077-C036 (D077)

Aussage: Isotroper Fall: I_{sigma_u}(t,e) = artanh(t)/t = I(t), unabhaengig von e; da L zwischen den Ruhesphaeren eine Isometrie ist, gilt L_* sigma_u = sigma_{Lu}.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chartIsotropic` – **PART** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 207)`
  - Begründung: die Wertfunktion artanh(t)/t mit Sonderfall t=0 ist als chartIsotropic definiert; das Sphaerenintegral, das diesen Wert erzeugt, fehlt.
- `CarmenCore.chart_isotropic_zero` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `CarmenCore.chartIsotropic 0 = 1`
  - Begründung: I(0)=1 als Sonderfall der Wertfunktion.

## D077-C037 (D077)

Aussage: Die Abweichung Delta I_mu(t,e) = I_mu(t,e) - I(t) bleibt bei gemeinsamer Transformation von Profil und Messrichtung invariant; im isotropen Spezialfall verschwindet sie identisch; die Projektion des zusaetzlichen Zustands auf die gewoehlichen Raumzeitvariablen ist der Standardboost.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_weighted_invariant` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → α) (f : α → ℝ),
  (∀ (x : α), f (T x) = f x) → CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: diskretes Analogon der relationalen Invarianz einer Beobachtbaren unter gemeinsamem Transport.

## D077-C045 (D077)

Aussage: Gleich gewichtetes tetraedrisches Beispiel: n_i·n_i = 1 und n_i·n_j = -1/3 fuer i ungleich j; daraus A_1 = A_2 = 0, A_3 = 2/9, A_4 = 8/135.

Status NUMERICAL_ONLY, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.label_gram` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (i j : Fin 4), CarmenCore.gram i j = if i = j then 1 else -1 / 3`
  - Begründung: gram i j = if i=j then 1 else -1/3: die genannten Tetraeder-Skalarprodukte als Gram-Matrix.
- `CarmenCore.label_offdiag` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (i j : Fin 4), i ≠ j → CarmenCore.gram i j = -1 / 3`
  - Begründung: gram i j = -1/3 fuer i ungleich j: Nebendiagonale.
- `CarmenCore.label_unit` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (i : Fin 4), CarmenCore.gram i i = 1`
  - Begründung: gram i i = 1: Diagonale.
- `CarmenCore.labelVector` – **PART** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 15)`
  - Begründung: Definition der Tetraeder-Richtungsvektoren labelVector i k = if i=k then 3 else -1 (normiert /12), aus der die Gram-Identitaeten folgen.
- `CarmenCore.v15_tetra_third_norm` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `1 / 4 + 3 / 4 * (-1 / 3) ^ 3 = 2 / 9`
  - Begründung: 1/4 + 3/4*(-1/3)^3 = 2/9: die A_3-Zahl als Auswertung des gleichgewichteten Mittels.
- `CarmenCore.v15_tetra_fourth_norm` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `1 / 4 + 3 / 4 * (-1 / 3) ^ 4 - 1 / 5 = 8 / 135`
  - Begründung: 1/4 + 3/4*(-1/3)^4 - 1/5 = 8/135: die A_4-Zahl als Auswertung.

## D077-C046 (D077)

Aussage: Die Zahlen A_3=2/9 und A_4=8/135 bleiben unter jedem gemeinsamen Lorentztransport von Beobachter und vier Richtungen erhalten; sie unterscheiden ein einzelnes Tetraeder vom isotropen Mass trotz gleichen zweiten Moments; sie sind keine vollstaendigen Invarianten (verschiedene Profile koennen dieselben Normen haben).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_weighted_invariant` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → α) (f : α → ℝ),
  (∀ (x : α), f (T x) = f x) → CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: Erhalt relationaler Beobachtbarer unter gemeinsamem Transport: das endliche Analogon der Invarianzbehauptung.

## D077-C050 (D077)

Aussage: Kollinearer Teil der Aberration beim passiven x-Boost: n'_x = (n_x - beta)/(1 - beta n_x); der inverse Boost (beta durch -beta ersetzt) invertiert diese Richtungsabbildung. (Die d- und Querformeln sind separat in C051 erfasst.)

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.v15Aberration` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 68)`
  - Begründung: def v15Aberration b x = (x-b)/(1-b*x): exakt die n'_x-Formel (n_x durch x, beta durch b).
- `CarmenCore.v15_aberration_inverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (b x : ℝ), 1 - b * x ≠ 0 → 1 - b ^ 2 ≠ 0 → CarmenCore.v15Aberration (-b) (CarmenCore.v15Aberration b x) = x`
  - Begründung: v15Aberration (-b) (v15Aberration b x) = x: "Der inverse Boost hat -beta".
- `CarmenCore.v15_aberration_den` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (b x : ℝ), |b| < 1 → |x| ≤ 1 → 0 < 1 - b * x`
  - Begründung: 0 < 1-b*x fuer |b|<1, |x|<=1: der Positivitaetsbaustein des Nenners.

## D077-C052 (D077)

Aussage: Die Formeln sind die klassische relativistische Aberration; die Moebius-Karte aus V14 tritt damit auch bei der Richtungsabbildung auf.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15Aberration` – **PART** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 68)`
  - Begründung: die kollineare Moebiusabbildung (x-b)/(1-bx) ist formalisiert; die Identifikation mit der klassischen Aberration ist eine Deutung.
- `CarmenCore.v15_aberration_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (b x : ℝ), 1 - b * x ≠ 0 → 1 - b ^ 2 ≠ 0 → CarmenCore.v15Aberration (-b) (CarmenCore.v15Aberration b x) = x`
  - Begründung: die Inversion der Moebiusabbildung ist formalisiert.

## D077-C053 (D077)

Aussage: Der Bildmasstransport auf der Sphaere bleibt bijektiv; bei festgehaltenem Koordinatenbeobachter wird ein urspruenglich isotropes Profil im Allgemeinen anisotrop.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_weighted_roundtrip` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (R : δ → α),
  Function.LeftInverse R T → ∀ (f : α → ℝ), CarmenCore.v15Weighted w (R ∘ T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: endliche Bijektivitaets-/Roundtrip-Eigenschaft des Transports.
- `CarmenCore.v15_label_roundtrip` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} (p : ι → α) (T : α → δ) (R : δ → α),
  Function.LeftInverse R T → R ∘ T ∘ p = p`
  - Begründung: Punkte kehren unter der Rueckabbildung zurueck.

## D077-C054 (D077)

Aussage: Fuer ein Winkelmass mit Dichte bezueglich des Raumwinkels gilt dOmega' = dOmega / d^2, weil d n'_x/d n_x = (1-beta^2)/(1-beta n_x)^2; folglich transformiert die normierte Zaehldichte mit dem Faktor d^2; Energie- oder Intensitaetsgewichte benoetigen andere, explizit definierte Faktoren.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_aberration_square` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (b x : ℝ), 1 - b * x ≠ 0 → 1 - CarmenCore.v15Aberration b x ^ 2 = (1 - b ^ 2) * (1 - x ^ 2) / (1 - b * x) ^ 2`
  - Begründung: kollineare Hilfsidentitaet 1 - A^2 = (1-b^2)(1-x^2)/(1-bx)^2 zur Normierung aberrierter Richtungen; die sphaeerische Jacobi-Determinante selbst fehlt.

## D077-C059 (D077)

Aussage: Zusammenfassung: V15 liefert eine bedingte mathematische Erweiterung der Zustandsbeschreibung mit vollstaendiger Invertierbarkeit, Gruppenkomposition, Wigner-Rotation, Erhaltung des Minkowski-Intervalls, kovariantem Momententransport und isotropem Spezialfall.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_cocycle` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {G : Type u_1} [inst : Group G] (L2 L1 B0 B1 B2 : G), B2⁻¹ * L2 * B1 * (B1⁻¹ * L1 * B0) = B2⁻¹ * (L2 * L1) * B0`
  - Begründung: Gruppenkomposition: das abstrakte Kokyklusgesetz.
- `CarmenCore.v15_boost_interval` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ),
  g ^ 2 - s ^ 2 = 1 → (CarmenCore.v15Boost g s t x).1 ^ 2 - (CarmenCore.v15Boost g s t x).2 ^ 2 = t ^ 2 - x ^ 2`
  - Begründung: Erhaltung des Intervalls im 1+1-Schnitt.
- `CarmenCore.v15_boost_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ),
  g ^ 2 - s ^ 2 = 1 →
    CarmenCore.v15Boost g (-s) (CarmenCore.v15Boost g s t x).1 (CarmenCore.v15Boost g s t x).2 = (t, x)`
  - Begründung: Invertierbarkeit im 1+1-Schnitt.
- `CarmenCore.v15_weighted_roundtrip` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (R : δ → α),
  Function.LeftInverse R T → ∀ (f : α → ℝ), CarmenCore.v15Weighted w (R ∘ T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: Invertierbarkeit des endlichen Transports.
- `CarmenCore.v15_weighted_invariant` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → α) (f : α → ℝ),
  (∀ (x : α), f (T x) = f x) → CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: Invarianz relationaler Beobachtbarer, diskret.

## D077-C064 (D077)

Aussage: Behauptung ueber das Lean-Modul MomentTransport.lean: es enthaelt die algebraischen Beweisglieder, endliche gewichtete Transporte, das abstrakte Kokyklusgesetz und die Anisotropiezahlen.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_boost_interval` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ),
  g ^ 2 - s ^ 2 = 1 → (CarmenCore.v15Boost g s t x).1 ^ 2 - (CarmenCore.v15Boost g s t x).2 ^ 2 = t ^ 2 - x ^ 2`
  - Begründung: algebraisches Beweisglied, Quelle Zeile 43.
- `CarmenCore.v15_boost_comp` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s a b t x : ℝ),
  CarmenCore.v15Boost g s (CarmenCore.v15Boost a b t x).1 (CarmenCore.v15Boost a b t x).2 =
    CarmenCore.v15Boost (g * a + s * b) (g * b + s * a) t x`
  - Begründung: algebraisches Beweisglied, Quelle Zeile 54.
- `CarmenCore.v15_boost_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ),
  g ^ 2 - s ^ 2 = 1 →
    CarmenCore.v15Boost g (-s) (CarmenCore.v15Boost g s t x).1 (CarmenCore.v15Boost g s t x).2 = (t, x)`
  - Begründung: algebraisches Beweisglied, Quelle Zeile 50.
- `CarmenCore.v15_boost_null` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ),
  CarmenCore.v15Null (CarmenCore.v15Boost g s t x).1 (CarmenCore.v15Boost g s t x).2 =
    ((g - s) * (t + x), (g + s) * (t - x))`
  - Begründung: algebraisches Beweisglied, Quelle Zeile 59.
- `CarmenCore.v15_scale_interval` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (r : ℝ), r ≠ 0 → ∀ (z : ℝ × ℝ), (CarmenCore.v15Scale r z).1 * (CarmenCore.v15Scale r z).2 = z.1 * z.2`
  - Begründung: algebraisches Beweisglied, Quelle Zeile 26.
- `CarmenCore.v15_weighted_pullback` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (f : δ → ℝ),
  CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p (f ∘ T)`
  - Begründung: endlicher gewichteter Transport, Quelle Zeile 102.
- `CarmenCore.v15_weighted_roundtrip` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (R : δ → α),
  Function.LeftInverse R T → ∀ (f : α → ℝ), CarmenCore.v15Weighted w (R ∘ T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: endlicher gewichteter Transport, Quelle Zeile 110.
- `CarmenCore.v15_weighted_mass` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ),
  (CarmenCore.v15Weighted w (T ∘ p) fun x => 1) = CarmenCore.v15Weighted w p fun x => 1`
  - Begründung: endlicher gewichteter Transport, Quelle Zeile 115.
- `CarmenCore.v15_weighted_invariant` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → α) (f : α → ℝ),
  (∀ (x : α), f (T x) = f x) → CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: endlicher gewichteter Transport, Quelle Zeile 119.
- `CarmenCore.v15_cocycle` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {G : Type u_1} [inst : Group G] (L2 L1 B0 B1 B2 : G), B2⁻¹ * L2 * B1 * (B1⁻¹ * L1 * B0) = B2⁻¹ * (L2 * L1) * B0`
  - Begründung: abstraktes Kokyklusgesetz, Quelle Zeile 128.
- `CarmenCore.v15_tetra_third_norm` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `1 / 4 + 3 / 4 * (-1 / 3) ^ 3 = 2 / 9`
  - Begründung: Anisotropiezahl, Quelle Zeile 155.
- `CarmenCore.v15_tetra_fourth_norm` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `1 / 4 + 3 / 4 * (-1 / 3) ^ 4 - 1 / 5 = 8 / 135`
  - Begründung: Anisotropiezahl, Quelle Zeile 157.

## D079-C005 (D079)

Aussage: Algebraische Identitaet (quadratische Ergaenzung): U(s) = s[g(s-lambda/(2g))^2 + omega_0^2] mit omega_0^2 = m^2 - lambda^2/(4g), fuer alle s und die zulaessigen Parameter des Modells.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZ.V23.potential_square` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ (s m l g : ℝ), g ≠ 0 → m ^ 2 * s - l * s ^ 2 + g * s ^ 3 = s * (g * (s - l / (2 * g)) ^ 2 + (m ^ 2 - l ^ 2 / (4 * g)))`
  - Begründung: Dieselbe polynomiale Identitaet in denselben Groessen: m^2*s - l*s^2 + g*s^3 = s*(g*(s - l/(2*g))^2 + (m^2 - l^2/(4*g))) ist exakt die Behauptung mit omega_0^2 = m^2 - lambda^2/(4*g). Lean quantifiziert allgemeiner ueber alle reellen s,m,l,g mit g!=0, was den Fall des Manuskripts (m,lambda,g>0) umfasst; der Inhalt ist identisch, der Lean-Satz ist an keiner Stelle schwaecher.
- `SSZ.V23.potential_square._simp_1_1` – **PREREQUISITE_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False`
  - Begründung: Internes simp-Hilfslemma ((2=0)=False) aus dem Kernel-Beweis von potential_square (Division durch 2); Bestandteil desselben Beweises, keine eigene Manuskriptaussage.
- `SSZ.V23.potential_square._simp_1_2` – **PREREQUISITE_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False`
  - Begründung: Internes simp-Hilfslemma ((3=0)=False) aus dem Kernel-Beweis von potential_square (Division durch 3); keine eigene Manuskriptaussage.
- `SSZ.V23.potential_square._simp_1_3` – **PREREQUISITE_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False`
  - Begründung: Internes simp-Hilfslemma ((4=0)=False) aus dem Kernel-Beweis von potential_square (Division durch 4); keine eigene Manuskriptaussage.
- `SSZ.V23.potential_square._simp_1_4` – **PREREQUISITE_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False`
  - Begründung: Internes simp-Hilfslemma (Produkt von Nichtnullwerten ist Nichtnull) aus dem Beweis von potential_square; keine eigene Manuskriptaussage.
- `SSZ.V23.potential_square._simp_1_5` – **PREREQUISITE_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False`
  - Begründung: Internes simp-Hilfslemma (natuerliche Potenzen eines Nichtnullwerts sind Nichtnull) aus dem Beweis von potential_square; keine eigene Manuskriptaussage.
- `SSZ.V23.potential_square._simp_1_6` – **PREREQUISITE_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False`
  - Begründung: Internes simp-Hilfslemma (ganzzahlige Potenzen in Gruppen mit Null) aus dem Beweis von potential_square; keine eigene Manuskriptaussage.
- `SSZ.V23.potential_square._simp_1_7` – **PREREQUISITE_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False`
  - Begründung: Internes simp-Hilfslemma (Nachfolger von n ist nicht null, CharZero) aus dem Beweis von potential_square; keine eigene Manuskriptaussage.

## D079-C007 (D079)

Aussage: Das Potential ist nichtnegativ, U>=0, und verschwindet auf dem Zustandsbereich s=|Psi|^2>=0 nur bei s=0.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V23.potential_lower` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ (s g a b : ℝ), 0 ≤ s → 0 ≤ g → s * b ≤ s * (g * (s - a) ^ 2 + b)`
  - Begründung: Beweist s*b <= s*(g*(s-a)^2+b), also mit a=lambda/(2g), b=omega_0^2 die Stufe U(s) >= omega_0^2 * s; daraus folgt U>=0 erst nach Einsetzen von b>0. Die Charakterisierung {s>=0 : U(s)=0} = {0} fehlt.

## D079-C008 (D079)

Aussage: Das Minimum von U(s)/s ueber s>0 liegt bei s=lambda/(2g) und hat den Wert omega_0^2; dieser ist strikt kleiner als m^2.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V23.potential_lower` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ (s g a b : ℝ), 0 ≤ s → 0 ≤ g → s * b ≤ s * (g * (s - a) ^ 2 + b)`
  - Begründung: Liefert die untere Schranke omega_0^2 * s <= U(s), also U(s)/s >= omega_0^2 fuer s>0; die Lage des Minimums bei s=lambda/(2g), das Erreichen der Schranke und omega_0^2 < m^2 fehlen.

## D079-C024 (D079)

Aussage: Die zweite Ableitung von E_Q[F_x] bei x=1 ist 12A+6C>0; die Funktion ist fuer x>0 strikt konvex.

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V23.dilation_curvature` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ (a c : ℝ), 0 < a → 0 ≤ c → 0 < 12 * a + 6 * c`
  - Begründung: Beweist 12*a+6*c > 0 unter 0<a, 0<=c - exakt den Positivitaetsschritt der Behauptung. Die Differentiation E''(x)=12A x^{-5}+6Cx und die strikte Konvexitaet fuer alle x>0 fehlen.

## D079-C027 (D079)

Aussage: Hauptdruecke radialer Profile: p_r = omega^2 F^2 + F'^2 - U, p_t = omega^2 F^2 - F'^2 - U, mittlerer Druck p = (p_r+2p_t)/3 = omega^2 F^2 - U - F'^2/3.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V23.stress_difference` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ (a b c : ℝ), a + b - c - (a - b - c) = 2 * b`
  - Begründung: Beweist die Differenzidentitaet (a+b-c)-(a-b-c)=2b; mit a=omega^2 F^2, b=F'^2, c=U genau p_r - p_t = 2 F'^2. Die Druckformeln (5),(6) selbst fehlen.

## D079-C028 (D079)

Aussage: Die radiale Gleichung liefert exakt die Gleichgewichtsbedingung p_r' + 2(p_r - p_t)/r = 0.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V23.stress_difference` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ (a b c : ℝ), a + b - c - (a - b - c) = 2 * b`
  - Begründung: Liefert p_r - p_t = 2F'^2 als einen Bestandteil der Gleichgewichtsbedingung; die Ableitung p_r' aus der radialen Gleichung und das Zusammensetzen fehlen.

## D079-C030 (D079)

Aussage: Die Virialidentitaet -3A+B+3C=0 ist gleichbedeutend mit Integral p = 0 (ueber R^3).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V23.virial_pressure` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ (a b c : ℝ), -3 * a + b + 3 * c = 0 → a - c - b / 3 = 0`
  - Begründung: Beweist die Vorwaertsrichtung -3a+b+3c=0 -> a-c-b/3=0, d.h. mit a=A, b=B, c=C: Virialidentitaet => Integral p = 0. Die Rueckrichtung und die Identifikation Integral p = A - C - B/3 (Integrale) fehlen.

## D079-C039 (D079)

Aussage: Analytische Energieschranke: Aus U >= omega_0^2 F^2 folgt E_Q >= Q^2/(4N) + omega_0^2 N >= omega_0 |Q|.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.V23.fixed_charge_lower` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ (q n w : ℝ), 0 < n → w * q ≤ q ^ 2 / (4 * n) + w ^ 2 * n`
  - Begründung: Beweist exakt die zweite Ungleichung der Kette in der Form w*q <= q^2/(4n) + w^2*n fuer n>0; im Manuskript ist Q>0 (Konvention C013), also |Q|=Q, und die Aussage stimmt ueberein. Die erste Ungleichung E_Q >= Q^2/(4N) + omega_0^2 N und die Herleitung aus U >= omega_0^2 F^2 fehlen.
- `SSZ.V23.potential_lower` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ (s g a b : ℝ), 0 ≤ s → 0 ≤ g → s * b ≤ s * (g * (s - a) ^ 2 + b)`
  - Begründung: Beweist die punktweise Stufe s*b <= s*(g*(s-a)^2+b), also U(s) >= omega_0^2 s mit a=lambda/(2g), b=omega_0^2; die Integration zu C >= omega_0^2 N fehlt.
- `SSZ.V23.charge_lower_identity` – **PREREQUISITE_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-V23/IntrinsicPhaseBinding`)
  - Typ: `∀ (q n w : ℝ), n ≠ 0 → q ^ 2 / (4 * n) + w ^ 2 * n - w * q = (q - 2 * w * n) ^ 2 / (4 * n)`
  - Begründung: Identitaet q^2/(4n)+w^2 n - w q = (q-2 w n)^2/(4n), aus der fixed_charge_lower die Ungleichung gewinnt (Scheitelform von Schritt 3); im Manuskript nicht als eigene Aussage genannt.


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

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.V16.denom` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-V16/Correlation`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 6)`
  - Begründung: der Integrand der behaupteten Darstellung ist 1/denom b q u; die Integralgleichung für K_q ist nicht formalisiert (K_q existiert in Lean nicht).

## D025-C016 (D025)

Aussage: Reihenentwicklung: Mit D = 1−b²+2b²(1−q)u(1−u) gilt 1−b² ≤ D ≤ 1; gleichmäßige Konvergenz auf |b| ≤ r < 1 erlaubt gliedweise Integration der geometrischen Reihe: K_q = 1 + ((2+q)/3)b² + ((7+6q+2q²)/15)b⁴ + O(b⁶); C_q = (q/3)b² + ((−2+18q+6q²)/45)b⁴ + O(b⁶).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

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

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.V16.fourth_orthogonal` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-V16/Correlation`)
  - Typ: `(-2 + 18 * 0 + 6 * 0 ^ 2) / 45 = -2 / 45`
  - Begründung: beweist die Spezialisierung des b⁴-Koeffizienten auf q=0: (−2)/45 = −2/45; die Aussage über C_0 selbst ist nicht formalisiert.

## D025-C020 (D025)

Aussage: Satz (endliche Inversion): Für festes 0<|b|<1 ist q ↦ K_q(b) eine Bijektion von [−1,1] auf [I,G]; durch Differentiation unter dem Integral gilt ∂_qK_q = ∫_0^1 2b²u(1−u)/D² du mit den Schranken b²/3 ≤ ∂_qK_q ≤ b²/(3(1−b²)²).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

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

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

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

## D032-C002 (D032)

Aussage: Definition: Das A-Untergitter ist das h-fache Z-Spann der drei Differenzen n_1-n_4, n_2-n_4, n_3-n_4; das B-Untergitter ist A + h*n_4. Die Tetraederrichtungen n_j sind die normierten Richtungen mit Vorzeichenprodukt +1 aus V6.

Status DEFINITION, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.tetra_difference_det_raw` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `2 * (0 * -2 - 2 * -2) - 2 * (2 * -2 - 0 * -2) + 0 * (2 * 2 - 0 * 0) = 16`
  - Begründung: Belegt konkret die lineare Unabhängigkeit der drei Differenzvektoren (Determinante 16) fuer die im Modell benutzte Koordinatenwahl; definiert aber die Untergitter nicht.

## D032-C003 (D032)

Aussage: Behauptung: Die drei Differenzvektoren sind linear unabhaengig; hn_4 hat in dieser Basis die Koeffizienten -1/4; daraus folgen die Disjunktheit der Untergitter A und B.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.tetra_difference_det_raw` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `2 * (0 * -2 - 2 * -2) - 2 * (2 * -2 - 0 * -2) + 0 * (2 * 2 - 0 * 0) = 16`
  - Begründung: Konkrete Zahlengleichheit (Determinante 16) fuer die eine Koordinatenwahl; belegt die Unabhaengigkeit nur fuer dieses Beispiel, nie EXACT fuer die allgemeine Behauptung.
- `SSZPaper.DiamondV11.tetra_difference_center` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (p1 p2 p3 p4 : ℝ), p1 + p2 + p3 + p4 = 0 → p1 - p4 + (p2 - p4) + (p3 - p4) = -4 * p4`
  - Begründung: Beweist die Koeffizientenbehauptung in verwandter Form: Aus p1+p2+p3+p4=0 folgt (p1-p4)+(p2-p4)+(p3-p4) = -4*p4, also die -1/4-Darstellung der vierten Richtung; der Disjunktheitsschluss fehlt.

## D032-C006 (D032)

Aussage: Behauptung: Fuer den Graphoperator K_h gilt die Energieidentitaet <u, K_h u> = (3/2h^2) * Summe ueber ungerichtete Kanten |u_x-u_y|^2 und damit Nichtnegativitaet (bis auf ein nicht naeher bestimmtes gemeinsames Zellgewicht).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.TraversalV10.edge_energy_identity` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZTraversalDensity`)
  - Typ: `∀ (u v : ℝ), u * (u - v) + v * (v - u) = (u - v) ^ 2`
  - Begründung: Belegt den Kantenterm u*(u-v)+v*(v-u)=(u-v)^2, den Baustein der Kantenquadratform.
- `SSZPaper.TraversalV10.laplace_symbol_nonnegative` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZTraversalDensity`)
  - Typ: `∀ (c1 c2 c3 c4 h : ℝ), c1 ≤ 1 → c2 ≤ 1 → c3 ≤ 1 → c4 ≤ 1 → 0 ≤ 3 * (4 - c1 - c2 - c3 - c4) / (2 * h ^ 2)`
  - Begründung: Belegt die Nichtnegativitaet des Operatorsymbols (3*(4-c1-c2-c3-c4))/(2h^2) >= 0 fuer c_j <= 1; ein Hilfsschritt der Positivitaet, nicht die Energieidentitaet.

## D032-C007 (D032)

Aussage: Behauptung: Die Fouriertransformation des Operators auf den beiden Untergittern liefert die 2x2-Matrix K_h(k) = (3/2h^2) * [[4, -S], [-conj(S), 4]] mit S(k) = Summe_j e^{i h k . n_j}, und die Eigenwerte (beide Ausbreitungszweige) sind Lambda_pm(k) = (3/2h^2) (4 +- |S|).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.spectral_root_minus` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (W s : ℝ), (W - (W - s)) ^ 2 - s ^ 2 = 0`
  - Begründung: Belegt, dass W-s die charakteristische Gleichung (W-x)^2-s^2=0 loest (der akustische Zweig als Nullstelle).
- `SSZPaper.DiamondV11.spectral_root_plus` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (W s : ℝ), (W - (W + s)) ^ 2 - s ^ 2 = 0`
  - Begründung: Belegt dasselbe fuer W+s (der optische Zweig).
- `SSZPaper.DiamondV11.spectral_gap` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (W s : ℝ), W + s - (W - s) = 2 * s`
  - Begründung: Belegt den Zweigabstand (W+s)-(W-s)=2s, also im Modell 2|S|/(2h^2)*3/2; kein Ersatz fuer die Fourierherleitung.
- `SSZPaper.DiamondV11.acoustic_nonnegative` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (W s : ℝ), s ≤ W → 0 ≤ W - s`
  - Begründung: Belegt die Nichtnegativitaet des akustischen Zweigs W-s >= 0 unter s <= W.

## D032-C008 (D032)

Aussage: Behauptungen: (a) die charakteristische Gleichung (4-x)^2-|S|^2=0 liefert beide Zweige; (b) fuer S != 0 ist der Vektor (S/|S|, 1)/sqrt(2) der akustische Eigenvektor; (c) bei S = 0 sind beide Zweige entartet; (d) die obere Schranke 12/h^2 wird bei k = 0 im optischen Zweig erreicht.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.optical_upper` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (W s : ℝ), s ≤ W → W + s ≤ 2 * W`
  - Begründung: Belegt die Schrankenabschaetzung W+s <= 2W (mit W=4, s=|S|<=4 ergibt das 12/h^2); die Erreichung bei k=0 fehlt.
- `SSZPaper.TraversalV10.laplace_symbol_upper` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZTraversalDensity`)
  - Typ: `∀ (c1 c2 c3 c4 h : ℝ),
  h ≠ 0 → -1 ≤ c1 → -1 ≤ c2 → -1 ≤ c3 → -1 ≤ c4 → 3 * (4 - c1 - c2 - c3 - c4) / (2 * h ^ 2) ≤ 12 / h ^ 2`
  - Begründung: Belegt die globale Symbolschranke (3*(4-c1-...-c4))/(2h^2) <= 12/h^2.
- `SSZPaper.TraversalV10.laplace_symbol_corner` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZTraversalDensity`)
  - Typ: `∀ (h : ℝ), 3 * (4 - -1 - -1 - -1 - -1) / (2 * h ^ 2) = 12 / h ^ 2`
  - Begründung: Konkrete Zahlengleichheit der Grenzauswertung (3*(4+4))/(2h^2)=12/h^2; nur der Eckwert, nie EXACT fuer die allgemeine Erreichungsbehauptung.

## D032-C010 (D032)

Aussage: Behauptung: Fuer die Tetraedermomente M_j(k) = (1/4) Summe_i (k . n_i)^j gilt M_1(k) = 0 und M_2(k) = |k|^2/3 fuer alle k (Summe der normierten Tetraederrichtungen verschwindet; Summe ihrer Quadrate = (4/3)|k|^2).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZPaper.Angular.raw_moment_one` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZAngularMoments`)
  - Typ: `∀ (x y z : ℝ), SSZPaper.Angular.rawMoment 1 x y z = 0`
  - Begründung: Lean definiert rawMoment als Projektionssumme (1/4)*Summe ueber die (unnormalisierte) Tetraederfamilie (x+-y+-z); laut Moduldocstring sind physikalische Projektionen diese geteilt durch sqrt(3), also ist M_1 = rawMoment 1 / sqrt(3). Die Aussage rawMoment 1 = 0 ist daher exakt dieselbe Aussage wie M_1 = 0, gleiche Staerke (fuer alle k), kernelgeprueft.
- `SSZPaper.Angular.raw_moment_two` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZAngularMoments`)
  - Typ: `∀ (x y z : ℝ), SSZPaper.Angular.rawMoment 2 x y z = x ^ 2 + y ^ 2 + z ^ 2`
  - Begründung: rawMoment 2 x y z = x^2+y^2+z^2 ist nach der dokumentierten Normierung (M_2 = rawMoment 2 / 3) exakt die Aussage M_2 = |k|^2/3 fuer alle k; gleicher Inhalt und gleiche Staerke, kernelgeprueft.

## D032-C014 (D032)

Aussage: Behauptungen: Fuer gleichverteilte (Haar-gemittelte) Richtungen gelten E M_4 = |k|^4/5, E M_6 = |k|^6/7 und E M_3^2 = 4|k|^6/315; die letzte Behauptung wird auf die Parameterform M_3 = 2xyz/sqrt(3) und das Kugelmoment E x^2 y^2 z^2 = 1/105 gestuetzt.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.Angular.raw_moment_three` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZAngularMoments`)
  - Typ: `∀ (x y z : ℝ), SSZPaper.Angular.rawMoment 3 x y z = 6 * x * y * z`
  - Begründung: rawMoment 3 x y z = 6xyz ist nach Normierung (Division durch (sqrt 3)^3) exakt die genannte Parameterform M_3 = 2xyz/sqrt(3); sie wird im Manuskript aber nur benannt, nicht bewiesen, und deckt nicht die Momentaussage selbst.

## D032-C015 (D032)

Aussage: Behauptung: Haar-gemittelte Dispersion E Lambda_- = |k|^2 - h^2|k|^4/20 + h^4|k|^6/7560 + O(h^6|k|^8).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.haar_sixth_correction` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `1 / 840 - 4 / 315 / 12 = 1 / 7560`
  - Begründung: Belegt die Bruchrechnung des h^4-Koeffizienten 1/840 - (4/315)/12 = 1/7560; konkrete Zahlengleichheit und damit nur ein Schritt des Arguments, nie EXACT fuer den allgemeinen Entwicklungssatz.

## D032-C018 (D032)

Aussage: Behauptung: Die scharfe strikte CFL-Stabilitaetsbedingung fuer alle Nichtnullmoden der gewaehlten Regel ist r = v_c Delta t / h < 1/sqrt(3); 'scharf' behauptet sowohl Stabilitaet unterhalb als auch Verlust der Stabilitaet am Endpunkt.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.TraversalV10.cfl_strict` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZTraversalDensity`)
  - Typ: `∀ (r L : ℝ), 0 ≤ r → L ≤ 12 → 3 * r < 1 → r * L < 4`
  - Begründung: Belegt die Hilfsabschaetzung r*L < 4 aus L <= 12 und 3r < 1, den arithmetischen Baustein der CFL-Bedingung; nicht die Modenanalyse.
- `SSZPaper.TraversalV10.leapfrog_positive` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZTraversalDensity`)
  - Typ: `∀ (x y q : ℝ), q ^ 2 < 1 → x ≠ 0 ∨ y ≠ 0 → 0 < x ^ 2 + y ^ 2 - 2 * q * x * y`
  - Begründung: Belegt die Positivitaet der Leapfrog-Energieform fuer q^2 < 1; Stabilitaetsbaustein fuer den skalaren Fall, nicht fuer beide Zweige.

## D032-C019 (D032)

Aussage: Behauptung: Der akustische Nullmodus (k = 0, akustischer Zweig) ist ungedaempft und linear (freie Ausbreitung); am CFL-Endpunkt kann der optische Modus bei Nullwellenzahl linear in n wachsen.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.second_order_double_root_plus` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiscreteNoGo`)
  - Typ: `∀ (A B : ℝ) (n : ℕ), A + B * ↑(n + 2) = 2 * (A + B * ↑(n + 1)) - (A + B * ↑n)`
  - Begründung: Belegt, dass A+B*(n+2) = 2*(A+B*(n+1))-(A+B*n) gilt: die lineare Folge loest die Rekursion mit Doppelwurzel +1 (linear wachsender Modus).
- `SSZPaper.second_order_double_root_minus` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiscreteNoGo`)
  - Typ: `∀ (A B : ℝ) (n : ℕ),
  (-1) ^ (n + 2) * (A + B * ↑(n + 2)) = -2 * ((-1) ^ (n + 1) * (A + B * ↑(n + 1))) - (-1) ^ n * (A + B * ↑n)`
  - Begründung: Belegt dasselbe fuer die alternierende Doppelwurzel -1 (linear wachsender Modus mit Vorzeichenwechsel).
- `SSZPaper.second_order_endpoint_degenerate` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiscreteNoGo`)
  - Typ: `∀ (v : ℝ), SSZPaper.waveEnergy 1 v v = 0 ∧ SSZPaper.waveEnergy (-1) (-v) v = 0`
  - Begründung: Belegt die Entartung der Energieform am Endpunkt (waveEnergy 1 v v = 0 und waveEnergy (-1) (-v) v = 0), den Baustein des Endpunktverhaltens.

## D032-C020 (D032)

Aussage: Behauptung: Die diskrete Energieinvariante aus V10 (Erhaltung der quadratischen Form unter der Leapfrog-Rekursion) gilt auf beiden Ausbreitungszweigen des Diamantmodells.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.second_order_energy_conserved` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiscreteNoGo`)
  - Typ: `∀ (a u v : ℝ), SSZPaper.waveEnergy a (2 * a * u - v) u = SSZPaper.waveEnergy a u v`
  - Begründung: Belegt die Erhaltung der skalaren Energieform waveEnergy unter dem Leapfrog-Schritt; der Skalarfall der behaupteten Invariante.
- `SSZPaper.TraversalV10.leapfrog_invariant` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZTraversalDensity`)
  - Typ: `∀ (x y z q : ℝ), z = 2 * q * y - x → z ^ 2 + y ^ 2 - 2 * q * z * y = y ^ 2 + x ^ 2 - 2 * q * y * x`
  - Begründung: Belegt dieselbe Invarianz in ungeschriebener Form (z^2+y^2-2qzy = y^2+x^2-2qyx unter z=2qy-x).
- `SSZPaper.second_order_energy_nonnegative` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiscreteNoGo`)
  - Typ: `∀ (a u v : ℝ), a ^ 2 ≤ 1 → 0 ≤ SSZPaper.waveEnergy a u v`
  - Begründung: Belegt die Nichtnegativitaet der Energieform unter a^2 <= 1 (Stabilitaetsbereich).
- `SSZPaper.second_order_energy_decomposition` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiscreteNoGo`)
  - Typ: `∀ (a u v : ℝ), SSZPaper.waveEnergy a u v = (u - a * v) ^ 2 + (1 - a ^ 2) * v ^ 2`
  - Begründung: Belegt die Quadrat-Ergaenzung waveEnergy = (u-av)^2 + (1-a^2)v^2, den Baustein der Stabilitaetsanalyse.

## D032-C022 (D032)

Aussage: Behauptung des begruenden Nebensatzes mit eigenem Gehalt: Fuer alle Einheitsvektoren e gilt M_4(e) >= 1/9 (Untergrenze des vierten Tetraedermoments).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZPaper.Angular.raw_moment_four_lower` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZAngularMoments`)
  - Typ: `∀ (x y z : ℝ), x ^ 2 + y ^ 2 + z ^ 2 = 1 → 1 ≤ SSZPaper.Angular.rawMoment 4 x y z`
  - Begründung: Lean beweist fuer alle x,y,z mit x^2+y^2+z^2=1: 1 <= rawMoment 4 x y z. Nach der im Moduldocstring dokumentierten Normierung (M_4 = rawMoment 4 / 9, da die unnormalisierten Richtungen Faktor sqrt(3) tragen) ist das exakt dieselbe Aussage wie M_4(e) >= 1/9 fuer alle Einheitsvektoren; gleicher Inhalt, gleiche Staerke, kernelgeprueft.

## D032-C023 (D032)

Aussage: Behauptung: Unter strikter CFL-Stabilitaet (r < 1/sqrt(3), also r^2 < 1/3) ist der fuehrende Korrekturterm h^2(r^2|k|^4/12 - M_4/4) negativ; mit M_4(k) = |k|^4 M_4(e) laeuft das auf r^2/12 < M_4(e)/4 hinaus.

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZPaper.DiamondV11.leading_dispersion_negative` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (r2 m4 : ℝ), r2 < 1 / 3 → 1 / 9 ≤ m4 → r2 / 12 - m4 / 4 < 0`
  - Begründung: Lean beweist fuer alle reellen r2, m4: r2 < 1/3 und 1/9 <= m4 impliziert r2/12 - m4/4 < 0. Das ist exakt der Manuskriptschluss mit r2 = r^2 und m4 = M_4(e); der Faktor |k|^4 ist positive Buchfuehrung. Gleiche Voraussetzungen, gleiche Konklusion, kernelgeprueft.

## D032-C028 (D032)

Aussage: Behauptung: Wegen M_1 = 0 gilt arg S(k) = O(h^3), daher verursacht der Untergitter-Eigenvektor keinen Ordnungsverlust in der Konvergenz.

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.Angular.raw_moment_one` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZAngularMoments`)
  - Typ: `∀ (x y z : ℝ), SSZPaper.Angular.rawMoment 1 x y z = 0`
  - Begründung: Belegt die Eingabe M_1 = 0 (nach Normierung exakt); die Phasenbehauptung und der Ordnungsverlust-Schluss fehlen in Lean.

## D032-C033 (D032)

Aussage: Behauptung: Die scharfe asymptotische geometrische Projektionsgrenze ist v_dep(e) = (h/2 Delta t)(max_j e.n_j - min_j e.n_j) = (h/(sqrt(3) Delta t))(p+q); beide Gleichheiten werden behauptet, Schaerfe inklusive.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.tetra_front_projection` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDirectedGeometry`)
  - Typ: `∀ (c t : ℝ), 4 * (3 * c * t / (4 * √3)) = √3 * c * t`
  - Begründung: Belegt die Frontprojektionsrechnung 4*(3*c*t/(4*sqrt(3))) = sqrt(3)*c*t; verwandte Vier-Nachbarn-Geometrie mit demselben sqrt(3)-Faktor, aber andere Groesse (Frontgeschwindigkeit statt v_dep).
- `SSZPaper.tetra_front_exceeds_continuum` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDirectedGeometry`)
  - Typ: `∀ (c t : ℝ), 0 < c → 0 < t → c * t < √3 * c * t`
  - Begründung: Belegt c*t < sqrt(3)*c*t, die Front-Ueberhingung; Vorueberlegung zur Geometrie, nicht die v_dep-Formel.

## D032-C034 (D032)

Aussage: Behauptung: Aus p^2+q^2+s^2=1 folgt 1 <= p+q <= sqrt(2); als Beweisweg werden benannt: Untergrenze via 2pq >= s^2, Obergrenze via Cauchy-Schwarz.

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.front_lower_square` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (p q s : ℝ), p ^ 2 + q ^ 2 + s ^ 2 = 1 → s ^ 2 ≤ 2 * p * q → 1 ≤ (p + q) ^ 2`
  - Begründung: Beweist exakt die konditionale Untergrenze 1 <= (p+q)^2 unter s^2 <= 2pq und p^2+q^2+s^2=1; deckt aber nur eine der beiden Grenzen der Doppelabschaetzung.
- `SSZPaper.DiamondV11.front_upper_square` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (p q s : ℝ), p ^ 2 + q ^ 2 + s ^ 2 = 1 → (p + q) ^ 2 ≤ 2`
  - Begründung: Beweist die Obergrenze (p+q)^2 <= 2 unter p^2+q^2+s^2=1 (aequivalent zu p+q <= sqrt(2) bei p+q >= 0); deckt nur die zweite Grenze.

## D032-C035 (D032)

Aussage: Behauptung: Es gilt 1/(sqrt(3) r) <= v_dep/v_c <= sqrt(2)/(sqrt(3) r) (Kegelabschaetzung der strukturellen Abhaengigkeitsreichweite).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.front_lower_square` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (p q s : ℝ), p ^ 2 + q ^ 2 + s ^ 2 = 1 → s ^ 2 ≤ 2 * p * q → 1 ≤ (p + q) ^ 2`
  - Begründung: Liefert die konditionale Untergrenze 1 <= p+q, die in die linke Seite der Kegelabschaetzung eingeht.
- `SSZPaper.DiamondV11.front_upper_square` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (p q s : ℝ), p ^ 2 + q ^ 2 + s ^ 2 = 1 → (p + q) ^ 2 ≤ 2`
  - Begründung: Liefert die Obergrenze p+q <= sqrt(2) fuer die rechte Seite.

## D032-C041 (D032)

Aussage: Behauptung: Die Paarvarianz-Identitaet liefert k^T C k = (3/4W) Summe_{i<j} b_i b_j [k . (n_i - n_j)]^2.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.pair_variance_four` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (a b c d x y z t : ℝ),
  (a + b + c + d) * (a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * t ^ 2) - (a * x + b * y + c * z + d * t) ^ 2 =
    a * b * (x - y) ^ 2 + a * c * (x - z) ^ 2 + a * d * (x - t) ^ 2 + b * c * (y - z) ^ 2 + b * d * (y - t) ^ 2 +
      c * d * (z - t) ^ 2`
  - Begründung: Beweist die Paarvarianz-Identitaet fuer vier Summanden: (Summe a)(Summe a x^2) - (Summe a x)^2 = Summe_{i<j} a_i a_j (x_i-x_j)^2; genau die im Manuskript nur benannte Identitaet, nicht aber der Schluss auf k^T C k.

## D032-C042 (D032)

Aussage: Behauptung: Wegen der drei unabhaengigen Differenzen n_i - n_4 ist die Steifigkeitsmatrix C positiv definit (die Paarvarianzformel verschwindet nur auf k = 0).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.pair_variance_four` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (a b c d x y z t : ℝ),
  (a + b + c + d) * (a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * t ^ 2) - (a * x + b * y + c * z + d * t) ^ 2 =
    a * b * (x - y) ^ 2 + a * c * (x - z) ^ 2 + a * d * (x - t) ^ 2 + b * c * (y - z) ^ 2 + b * d * (y - t) ^ 2 +
      c * d * (z - t) ^ 2`
  - Begründung: Belegt die Nichtnegativitaetsstruktur (Summe von Quadraten) der Quadratform.
- `SSZPaper.DiamondV11.tetra_difference_det_raw` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `2 * (0 * -2 - 2 * -2) - 2 * (2 * -2 - 0 * -2) + 0 * (2 * 2 - 0 * 0) = 16`
  - Begründung: Belegt die Unabhaengigkeit der Differenzen fuer die konkrete Koordinatenwahl (Determinante 16); nur Beispiel, keine allgemeine Aussage.

## D032-C043 (D032)

Aussage: Behauptung: Bei gleichen Gewichten b_j = b gilt C = bI (isotrope Steifigkeit).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.isotropic_weighted_raw` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (b x y z : ℝ),
  b * ((x + y + z) ^ 2 + (x - y - z) ^ 2 + (-x + y - z) ^ 2 + (-x - y + z) ^ 2) / 4 = b * (x ^ 2 + y ^ 2 + z ^ 2)`
  - Begründung: Beweist b*((x+y+z)^2+...)/4 = b*(x^2+y^2+z^2): die Isotropie der gewichteten Quadratform bei gleichen Gewichten in skalaren Koordinaten; belegt die Konsequenz C=bI auf Formebene, nicht die Matrixrechnung.

## D032-C046 (D032)

Aussage: Behauptung: Fuer die Stoerung b_j = b + eps d_j ist der Relaxationsterm (Beitrag von |S_b| zum akustischen Zweig) quadratisch in eps, und zwar weil Summe_j n_j = 0.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.Angular.raw_moment_one` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZAngularMoments`)
  - Typ: `∀ (x y z : ℝ), SSZPaper.Angular.rawMoment 1 x y z = 0`
  - Begründung: Belegt die Eingabe Summe n_j = 0 (aequivalent zu M_1 = 0 nach Normierung).
- `SSZPaper.DiamondV11.relaxation_quadratic` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (eps v w : ℝ), eps * v * (eps * w) = eps ^ 2 * v * w`
  - Begründung: Belegt die elementare eps-Struktur (eps*v)*(eps*w) = eps^2*v*w; nur der algebraische Baustein der Quadratsetzung.

## D032-C047 (D032)

Aussage: Behauptung: Die lineare Stoerung der Steifigkeitsmatrix ist delta C = (3/4) Summe_j d_j n_j n_j^T; ihre drei Diagonaleintraege sind identisch und jeweils Summe d_j / 4.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.weighted_diagonal_raw` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (a b c d : ℝ), (a * 1 ^ 2 + b * 1 ^ 2 + c * (-1) ^ 2 + d * (-1) ^ 2) / 4 = (a + b + c + d) / 4`
  - Begründung: Beweist (a*1^2+b*1^2+c*(-1)^2+d*(-1)^2)/4 = (a+b+c+d)/4: die Diagonalauswertung der vier ±1-Richtungen; konkret, nicht die allgemeine delta C-Ableitung.
- `SSZPaper.DiamondV11.cross_weight_witness` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (d : ℝ), (d - -d - -d + d) / 4 = d ∧ d + -d + -d + d = 0`
  - Begründung: Beweist fuer die d-Richtung: (d-(-d)-(-d)+d)/4 = d und d+(-d)+(-d)+d = 0, ein konkreter Kreuzterm-Witness der Stoerungsgeometrie.

## D032-C049 (D032)

Aussage: Behauptung: Fuer eine Welle entlang z fehlt die Plus-Polarisation: die benoetigte Bedingung delta C_xx = -delta C_yy mit delta C_xx != 0 ist nicht erreichbar (aus den gleichen Diagonalen folgt delta C_xx = delta C_yy, also delta C_xx = 0); ein xy-Scherterm ist dagegen darstellbar.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.plus_obstruction` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (x y : ℝ), x = y → x = -y → x = 0`
  - Begründung: Beweist den Kernschluss x = y und x = -y impliziert x = 0: genau die Obstruktionsarithmetik (gleiche Diagonalen schliessen die Plus-Paarung aus); die Polarisationssituation selbst ist nicht formalisiert.

## D032-C051 (D032)

Aussage: Behauptung (Hauptresultat des Abschnitts): Das fest orientierte Vier-Gewichte-Modell genuegt nicht fuer beide tensorfoermigen Polarisationsfreiheitsgrade der ART (Plus- und Kreuzpolarisation).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.plus_obstruction` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (x y : ℝ), x = y → x = -y → x = 0`
  - Begründung: Belegt den algebraischen Kern (Gleichheit plus Entgegengesetztheit erzwingt Null), auf dem die Plus-Polarisationsobstruktion beruht.

## D032-C056 (D032)

Aussage: Behauptung: Aus Zeittranslationssymmetrie folgt, dass E = 1/2 Summe a_x udot^2 + (C_h/2) Summe b_e (u_x-u_y)^2 + (M_q/2) Summe qdot^2 + (M_s/2) Summe sdot^2 + V(q,s) exakt erhalten und E >= 0 ist.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.total_exchange_zero` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (A B em ec : ℝ), em = -A + B → ec = A - B → em + ec = 0`
  - Begründung: Belegt den Bilanzschluss in Reinform: em = -A+B und ec = A-B ergeben em+ec = 0 (die Aufhebung der beiden Aenderungsraten); nicht die Herleitung der Raten.

## D032-C057 (D032)

Aussage: Behauptung: Direkte Kontrolle der Energiebilanz liefert Edot_m = -(1/2) Summe adot_x udot_x^2 + (C_h/2) Summe bdot_e (u_x-u_y)^2 und Edot_coeff = -Edot_m.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.DiamondV11.matter_exchange` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (a adot u udot f : ℝ), a * udot + adot * u = -f → adot * u ^ 2 / 2 + a * u * udot + f * u = -adot * u ^ 2 / 2`
  - Begründung: Beweist den Substitutionsschritt des Materieanteils: aus a*udot + adot*u = -f folgt adot*u^2/2 + a*u*udot + f*u = -adot*u^2/2; ein Baustein der Bilanzrechnung.
- `SSZPaper.DiamondV11.coefficient_exchange` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZDiamondFeedback`)
  - Typ: `∀ (M qdot qddot a u Vq : ℝ), M * qddot = a * u ^ 2 / 2 - Vq → M * qdot * qddot + Vq * qdot = a * qdot * u ^ 2 / 2`
  - Begründung: Beweist den analogen Substitutionsschritt des q-Anteils: aus M*qddot = a*u^2/2 - Vq folgt M*qdot*qddot + Vq*qdot = a*qdot*u^2/2.

## D032-C060 (D032)

Aussage: Behauptungen: Zwei reversible Materiefelder auf demselben Graphen koennen verschiedene positive Koeffizienten (a_i, b_i) besitzen; ihre isotropen Kegel sind verschieden, wenn b_1/a_1 != b_2/a_2.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.TraversalV10.density_common_factor_cone` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZTraversalDensity`)
  - Typ: `∀ (a b z : ℝ), z ≠ 0 → z * b / (z * a) = b / a`
  - Begründung: Beweist (z*b)/(z*a) = b/a: gemeinsame Faktoren heben sich im Kegelverhaeltnis; Baustein des Vergleichs.
- `SSZPaper.TraversalV10.density_cone_identity` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZTraversalDensity`)
  - Typ: `∀ (A C a b : ℝ), A ≠ 0 → C ≠ 0 → a = C ^ 3 / A → b = A * C → b / a = A ^ 2 / C ^ 2`
  - Begründung: Beweist b/a = A^2/C^2 unter a = C^3/A und b = A*C: das Kegelverhaeltnis im Dichteansatz; verwandte Verhaeltnisrechnung, nicht die hier behauptete Kegelverschiedenheit.

## D032-C061 (D032)

Aussage: Behauptung: Die bisherige Geometrie, Reversibilitaet und Energieerhaltung erzwingen keinen gemeinsamen Materiekegel (Existenz eines Modells mit zwei verschiedenen Kegeln widerlegt die Erzwungenheit).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.TraversalV10.density_common_factor_cone` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZTraversalDensity`)
  - Typ: `∀ (a b z : ℝ), z ≠ 0 → z * b / (z * a) = b / a`
  - Begründung: Belegt das Verhaeltnis-Rechnen, das den Vergleich der Kegelverhaeltnisse traegt; nicht die Erzwungenheitsaussage.

## D032-C066 (D032)

Aussage: Behauptung (uebernommen aus V10): Die V10-Kandidaten haben die optischen Indizes n_GR = (1+U/2)^3/(1-U/2) und n_exp = e^{2U}.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.exponential_optical_factor` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZGravityIdentities`)
  - Typ: `∀ (y : ℝ), Real.exp (-2 * y) = Real.exp (-y) ^ 2`
  - Begründung: Beweist Real.exp(-2*y) = Real.exp(-y)^2: die Exponentialidentitaet hinter der n_exp-Form; nur ein Baustein.
- `SSZPaper.TraversalV10.schwarzschild_spatial_density` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZTraversalDensity`)
  - Typ: `∀ (u : ℝ), (1 - u / 2) * (1 + u / 2) = 1 - u ^ 2 / 4`
  - Begründung: Beweist (1-u/2)*(1+u/2) = 1-u^2/4: einen algebraischen Baustein der Schwarzschild-Naeherung, aus der n_GR aufgebaut ist; nicht die Indexformel.

## D032-C070 (D032)

Aussage: Behauptung: Die Differenz der Ablenkwinkel ist alpha_exp - alpha_GR = (pi/4)(mu/d)^2 + O((mu/d)^3).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZPaper.deflection_second_order_difference` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-GM/SSZGravityIdentities`)
  - Typ: `∀ (eps : ℝ), 4 * eps + 4 * Real.pi * eps ^ 2 - (4 * eps + 15 * Real.pi / 4 * eps ^ 2) = Real.pi / 4 * eps ^ 2`
  - Begründung: Beweist fuer alle eps: 4*eps + 4*pi*eps^2 - (4*eps + 15*pi/4*eps^2) = pi/4*eps^2; das ist exakt der Einsetzungsschritt mit nu_exp = 2 und nu_GR = 7/4 (15*pi/4 = pi*(7/4+2)). Die O(eps^3)-Restkontrolle und die Herkunft der Reihen fehlen; als konkrete arithmetische Identitaet nie EXACT fuer den allgemeinen asymptotischen Satz.

## D041-C006 (D041)

Aussage: Zentrale Behauptung: Unter der Rapiditaetsdarstellung wird die Zusammensetzung von Bewegungen zur einfachen Addition χ′ = χ₁ + χ₂ (im PDF-Satzbild geprüft). D. h. entspricht die Kombination zweier Bewegungen mit Rapiditaeten χ₁, χ₂ (via Formel D041-C001) genau der Rapiditaet χ₁ + χ₂.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `RindlerFrequencyCounterexample.minkowski_pullback_coefficients` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Verwandt/RindlerFrequencyCounterexample`)
  - Typ: `∀ (u c N dt dx : ℝ),
  -(c * N * Real.cosh u * dt + Real.sinh u * dx) ^ 2 + (c * N * Real.sinh u * dt + Real.cosh u * dx) ^ 2 =
    -(c * N) ^ 2 * dt ^ 2 + dx ^ 2`
  - Begründung: Nachbarresultat, keine Deckung des Inhalts: Der Satz beweist, dass eine mit Hyperbelwinkel u (cosh u, sinh u) parametrisierte Transformation die Minkowski-Form −(c·N)²·dt² + dx² erhaelt (Kern cosh²u − sinh²u = 1). Das stuetzt die geometrische Boost-/Rapiditaetsdarstellung, sagt aber weder χ′ = χ₁ + χ₂ noch etwas zu v = 0 aus; die Additivitaet selbst ist in der Gruppe nicht formalisiert.

## D041-C009 (D041)

Aussage: In gekruemmter Raumzeit gilt das Argument lokal: statische und frei fallende Beobachter koennen verschiedene Geschwindigkeiten oder Frequenzen zuweisen, aber die zugrundeliegende Kinematik bleibt vollstaendig konsistent.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `RindlerFrequencyCounterexample.redshift_nontrivial` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Verwandt/RindlerFrequencyCounterexample`)
  - Typ: `∀ (a c x y : ℝ),
  0 < a →
    0 < c →
      0 < RindlerFrequencyCounterexample.lapse a c x →
        x < y →
          0 < RindlerFrequencyCounterexample.lapse a c x / RindlerFrequencyCounterexample.lapse a c y ∧
            RindlerFrequencyCounterexample.lapse a c x / RindlerFrequencyCounterexample.lapse a c y < 1`
  - Begründung: Spezialfall: Fuer zwei statische Rindler-Beobachter (flache Raumzeit, Lapse a = 1 + a·x/c²) beweist der Satz bei x < y und positivem Lapse, dass das Frequenzverhaeltnis wohldefiniert, positiv und echt kleiner als 1 ist — also nichttriviale, singulaerfreie Zuweisung verschiedener Frequenzen. Die Manuskriptaussage ist weiter: statische UND frei fallende Beobachter in gekruemmter Raumzeit, volle Konsistenz der Kinematik.

## D041-C021 (D041)

Aussage: Verschiedene Beobachter (statisch oder frei fallend) weisen unterschiedliche lokale Geschwindigkeiten und Frequenzen zu, aber keine dieser Situationen erzeugt eine algebraische Singularitaet bei v = 0.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `RindlerFrequencyCounterexample.redshift_nontrivial` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Verwandt/RindlerFrequencyCounterexample`)
  - Typ: `∀ (a c x y : ℝ),
  0 < a →
    0 < c →
      0 < RindlerFrequencyCounterexample.lapse a c x →
        x < y →
          0 < RindlerFrequencyCounterexample.lapse a c x / RindlerFrequencyCounterexample.lapse a c y ∧
            RindlerFrequencyCounterexample.lapse a c x / RindlerFrequencyCounterexample.lapse a c y < 1`
  - Begründung: Spezialfall: Fuer statische Rindler-Beobachter (flache Raumzeit) beweist der Satz wohldefinierte, nichttriviale Frequenzverhaeltnisse in (0,1) — verschiedene Beobachter, verschiedene endliche Frequenzen. Die Manuskriptaussage ist weiter: statische und frei fallende Beobachter in gekruemmter Raumzeit (nahe der Photonensphaere) und Abwesenheit einer Singularitaet speziell bei v = 0.

## D043-C005 (D043)

Aussage: Definition/Charakterisierung (mit [1,2] referenziert): Lorentztransformationen in flacher Raumzeit haben die Form x'^mu = Lambda^mu_nu x^nu mit der Bedingung Lambda^T eta Lambda = eta (Pseudo-Orthogonalitaet bzgl. der Minkowskimetric eta).

Status DEFINITION, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `RindlerFrequencyCounterexample.minkowski_pullback_coefficients` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Verwandt/RindlerFrequencyCounterexample`)
  - Typ: `∀ (u c N dt dx : ℝ),
  -(c * N * Real.cosh u * dt + Real.sinh u * dx) ^ 2 + (c * N * Real.sinh u * dt + Real.cosh u * dx) ^ 2 =
    -(c * N) ^ 2 * dt ^ 2 + dx ^ 2`
  - Begründung: Instanz derselben definierenden Eigenschaft: Lean beweist fuer eine konkrete hyperbolische (Rindler-artige) Karte in 1+1 Dimensionen die Erhaltung der Minkowski-Quadratform, also Lambda^T eta Lambda = eta fuer diese eine Matrixfamilie. Die allgemeine Charakterisierung aller Lorentztransformationen durch Lambda^T eta Lambda = eta (4 Dimensionen, SR-Metrik) wird in der Gruppe nicht formalisiert; daher WEAKER (Instanzbeispiel), nicht EXACT.

## D045-C010 (D045)

Aussage: Definition der lokalen Freifallgeschwindigkeit v_fall = √(2GM/r); sie soll den lokalen Gradienten der Raumzeit-Segmentierung quantifizieren.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.D045.fallSpeed` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 9)`
  - Begründung: Die definierte Geschwindigkeit ist √(2GM/r). Die Gradientendeutung ist eine physikalische Zusatzannahme.
- `SSZ.D045.fall_speed_decreases` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {G M a b : ℝ}, 0 < G * M → 0 < a → a < b → SSZ.D045.fallSpeed G M b < SSZ.D045.fallSpeed G M a`
  - Begründung: Der Betrag nimmt bei wachsendem positivem Radius strikt ab.

## D045-C013 (D045)

Aussage: Behauptete Äquivalenz: das Messbarkeitskriterium E_SR > E_GR sei „äquivalent“ dazu, dass γ_SR·v·τ = γ_GR·L; damit werden die Energiegrößen auf die Terme der Laufzeit-Zerlegung abgebildet (E_SR ↔ γ_SR·v·τ, E_GR ↔ γ_GR·L) und die Ungleichung durch eine Gleichung ersetzt.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.D045.balance_independent` – **DIFFERENT** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {G M m r c v γGR γSR L : ℝ},
  0 < G * M →
    0 < m →
      0 < r →
        0 < c →
          0 < v →
            0 < γGR →
              0 < γSR →
                0 < L →
                  ∀ (greater balanced : Prop),
                    ∃ E τ t,
                      0 < E ∧
                        0 < τ ∧
                          0 < t ∧
                            c * t = γGR * L + γSR * v * τ ∧
                              (E > SSZ.D045.gravityEnergy G M m r ↔ greater) ∧ (γSR * v * τ = γGR * L ↔ balanced)`
  - Begründung: Alle vier Wahrheitskombinationen von Energiedominanz und Laufzeitbalance sind unter der additiven Gleichung mit positiven Größen realisierbar.
- `SSZ.D045.common_conversion` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {Egr Esr k γGR γSR L v τ : ℝ},
  0 < k →
    Egr = k * (γGR * L) →
      Esr = k * (γSR * v * τ) → (Esr = Egr ↔ γSR * v * τ = γGR * L) ∧ (Esr > Egr ↔ γSR * v * τ > γGR * L)`
  - Begründung: Bei einem gemeinsamen positiven Umrechnungsfaktor entsprechen Gleichheit und strikte Ordnung jeweils derselben Relation.

## D045-C016 (D045)

Aussage: Definition des Sichtbarkeitsradius r_vis als der Radius, an dem die spezialrelativistische Kohärenz einer elektromagnetischen Welle gleich der von der lokalen Raumzeitkrümmung auferlegten gravitativen Segmentierung wird; formal die Schwellwertbedingung E_SR = E_GR.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.D045.threshold` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 13)`
  - Begründung: Die Schwelle ist als Gleichheit E_SR = m·v_fall² definiert. Messbarkeit ist kein Schluss aus der Definition.
- `SSZ.D045.threshold_unique` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {G M m E : ℝ}, 0 < G * M → 0 < m → 0 < E → ∃! r, 0 < r ∧ SSZ.D045.threshold G M m E r`
  - Begründung: Für positive Energie existiert genau ein positiver Schwellenradius.

## D045-C017 (D045)

Aussage: Hergeleitete Formel: aus der Schwellwertbedingung E_SR = E_GR mit v_fall(r) = √(2GM/r) und E_GR = m·v_fall² = 2GMm/r folgt r_vis = 2GM/(E_SR/m) (äquivalent r_vis = 2GMm/E_SR).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZ.D045.threshold_radius` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {G M m E r : ℝ},
  0 < G * M → 0 < m → 0 < r → SSZ.D045.threshold G M m E r → r = 2 * G * M / (E / m) ∧ r = 2 * G * M * m / E`
  - Begründung: Aus der Schwellenbedingung folgen beide Formen des Radius, 2GM/(E/m) und 2GMm/E.
- `SSZ.D045.threshold_formula` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {G M m E r : ℝ},
  0 < G * M → 0 < m → 0 < r → SSZ.D045.threshold G M m E r → 0 < E ∧ r = 2 * G * M / (E / m) ∧ r = 2 * G * M * m / E`
  - Begründung: Positivität der Energie folgt bereits aus der Schwelle.
- `SSZ.D045.gravity_energy_eq` – **PREREQUISITE_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {G M m r : ℝ}, 0 < G * M → 0 < r → SSZ.D045.gravityEnergy G M m r = 2 * G * M * m / r`
  - Begründung: Einsetzen der Fallgeschwindigkeit ergibt 2GMm/r.

## D045-C018 (D045)

Aussage: Parametrisierung und Formel: führt man den SR-Beitrag durch eine effektive Kohärenzskala v* ein (vermöge E_SR ~ m·v*²), so wird aus der Formel für r_vis: r_vis = 2GM/v*².

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.D045.radius_scale` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {G M m E v k : ℝ}, 0 < m → E = k * m * v ^ 2 → SSZ.D045.radius G M m E = 2 * G * M / (k * v ^ 2)`
  - Begründung: Bei E = k·m·v² geht k in den Nenner des Radius ein.
- `SSZ.D045.radius_scale_exact` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {G M m E v : ℝ}, 0 < m → E = m * v ^ 2 → SSZ.D045.radius G M m E = 2 * G * M / v ^ 2`
  - Begründung: Die angegebene Gleichung folgt für E = m·v².
- `SSZ.D045.scale_coefficient_iff` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {G M m E v k : ℝ},
  0 < G * M → 0 < m → 0 < v → 0 < k → E = k * m * v ^ 2 → (SSZ.D045.radius G M m E = 2 * G * M / v ^ 2 ↔ k = 1)`
  - Begründung: Bei positiven Größen gilt die angegebene exakte Formel genau für k = 1.

## D045-C019 (D045)

Aussage: Folgerung für die Beobachtbarkeit: energieschwache (Radio-)Wellen mit kleinem E_SR (kleinem v*) haben demnach einen großen Sichtbarkeitsradius und treten erst weit außerhalb des starken Gravitationsbereichs wieder auf; hochenergetische Photonen bleiben viel näher am kompakten Objekt beobachtbar.

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.D045.radius_energy_decreases` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {G M m a b : ℝ}, 0 < G * M → 0 < m → 0 < a → a < b → SSZ.D045.radius G M m b < SSZ.D045.radius G M m a`
  - Begründung: Der Radius fällt strikt mit steigender positiver Energie.
- `SSZ.D045.radius_speed_decreases` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {G M a b : ℝ}, 0 < G * M → 0 < a → a < b → 2 * G * M / b ^ 2 < 2 * G * M / a ^ 2`
  - Begründung: Der normierte Ausdruck 2GM/v² fällt für positives v.
- `SSZ.D045.radius_unbounded_at_zero` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {G M m : ℝ}, 0 < G * M → 0 < m → ∀ (R : ℝ), ∃ δ > 0, ∀ (E : ℝ), 0 < E → E < δ → R < SSZ.D045.radius G M m E`
  - Begründung: Für E → 0 von rechts übersteigt der Radius schließlich jede reelle Schranke.
- `SSZ.D045.above_threshold_iff` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Lichtlaufzeit`)
  - Typ: `∀ {G M m E r : ℝ}, 0 < G * M → 0 < E → 0 < r → (SSZ.D045.gravityEnergy G M m r < E ↔ SSZ.D045.radius G M m E < r)`
  - Begründung: Die strikte Energiebedingung entspricht dem Außenbereich des Schwellenradius.

## D049-C001 (D049)

Aussage: Hauptbehauptung des Abstracts: Aus der Forderung, dass der segmentbasierte Skalierungsfaktor γ_s mit dem GR-Rotverschiebungsfaktor γ_GR übereinstimmt, folgt die Dualität v_esc(r)·v_fall(r) = c². Auffälligkeit: Das Abstract schreibt für γ_s und γ_GR den Exponenten +1/2, der Rumpf durchgängig (1 − …)^(−1/2) (Zeilen 54, 101, 196); die Matching-Gleichung 1 − (c/v_fall)² = 1 − rs/r ist vom Vorzeichen des Exponenten unabhängig, die Herleitung trägt daher auch bei dieser Inkonsistenz.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZ.D049.abstract_duality` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `∀ {c rs r v : ℝ},
  0 < c → 0 < rs → rs < r → 0 < v → √(1 - (c / v) ^ 2) = √(1 - rs / r) → SSZ.D049.escape c rs r * v = c ^ 2`
  - Begründung: Die im Abstract gedruckte Gleichheit der Wurzeln impliziert v_esc·v_fall = c².
- `SSZ.D049.product_of_matching` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `∀ {c rs r v : ℝ},
  0 < c → 0 < rs → rs < r → 0 < v → SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r → SSZ.D049.escape c rs r * v = c ^ 2`
  - Begründung: Auch die Gleichheit der Kehrwerte im Haupttext liefert das Produkt.

## D049-C009 (D049)

Aussage: Einführung der Fallgeschwindigkeit v_fall als komplementäre Größe („effective inward velocity imposed by spacetime segmentation“) und Definition des Skalierungsfaktors γ_s = 1/√(1 − (c/v_fall)²) unter den Bedingungen r > rs, v_fall ≥ c, rs = 2GM/c². Die Darstellung setzt γ_s hier bereits gleich (1 − rs/r)^(−1/2); diese Gleichheit wird erst in §2.3 über das Übereinstimmungs-Postulat (D049-C015) gerechtfertigt. Auffällig: hier v_fall ≥ c, in §2.3 dagegen v_fall > c (Zeilen 119 und 140).

Status DEFINITION, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.D049.gammaS` – **PART** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 14)`
  - Begründung: Die Formel für den Skalierungsfaktor ist auf dem regulären Zweig definiert.
- `SSZ.D049.matching_iff` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `∀ {c rs r v : ℝ},
  0 < c → 0 < rs → rs < r → 0 < v → (SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r ↔ v = SSZ.D049.fall c rs r)`
  - Begründung: Die Gleichheit der Faktoren ist für positive Beträge genau durch die explizite Fallgeschwindigkeit charakterisiert.

## D049-C010 (D049)

Aussage: Aus den eingeführten Größen folgt die Dualität v_esc·v_fall = c².

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZ.D049.product_of_matching` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `∀ {c rs r v : ℝ},
  0 < c → 0 < rs → rs < r → 0 < v → SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r → SSZ.D049.escape c rs r * v = c ^ 2`
  - Begründung: Unter dem Matching folgt die Produktgleichung. Die physikalische Gültigkeit des Matchings bleibt offen.
- `SSZ.D049.product` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `∀ {rs r : ℝ}, 0 < rs → 0 < r → ∀ (c : ℝ), SSZ.D049.escape c rs r * SSZ.D049.fall c rs r = c ^ 2`
  - Begründung: Auch die beiden expliziten Wurzelformeln liefern das Produkt direkt.

## D049-C012 (D049)

Aussage: Explizite Definition: v_esc = √(2GM/r) = c√(rs/r) mit rs = 2GM/c²; die Gleichheit mit c√(rs/r) ist unmittelbare Umformung unter der rs-Definition.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZ.D049.newton_escape` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `∀ {c r G M : ℝ}, 0 < c → 0 < G → 0 < M → 0 < r → √(2 * G * M / r) = SSZ.D049.escape c (2 * G * M / c ^ 2) r`
  - Begründung: Für rs = 2GM/c² ist √(2GM/r) = c√(rs/r).
- `SSZ.D049.escape` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 10)`
  - Begründung: Die rechte Seite definiert die Fluchtgeschwindigkeit.

## D049-C014 (D049)

Aussage: Wiederholte Definition des Skalierungsfaktors γ_s = 1/√(1 − (c/v_fall)²) im Theorierahmen (identisch zur Einführung in §1, Zeilen 53–56).

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `SSZ.D049.gammaS` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 14)`
  - Begründung: Die wiederholte Definition ist der Kehrwert der Wurzel auf dem regulären Zweig.

## D049-C016 (D049)

Aussage: Unter dem Mapping γ_s = γ_GR gilt v_fall/c = √(r/rs) und damit v_fall > c (für r > rs).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZ.D049.fall_ratio_of_matching` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `∀ {c rs r v : ℝ},
  0 < c → 0 < rs → rs < r → 0 < v → SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r → v / c = √(r / rs) ∧ c < v`
  - Begründung: Die Quotientenformel und v_fall > c werden aus dem Matching abgeleitet.
- `SSZ.D049.unique_match` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `∀ {c rs r : ℝ}, 0 < c → 0 < rs → rs < r → ∃! v, c < v ∧ SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r`
  - Begründung: Für jeden Außenradius existiert genau eine passende Geschwindigkeit oberhalb c.

## D049-C017 (D049)

Aussage: Dualität: (v_esc/c)·(v_fall/c) = √(rs/r)·√(r/rs) = 1, also v_esc·v_fall = c², für r > rs und v_fall > c.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZ.D049.duality_of_matching` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `∀ {c rs r v : ℝ},
  0 < c →
    0 < rs →
      rs < r →
        0 < v →
          SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r →
            SSZ.D049.escape c rs r / c * (v / c) = 1 ∧ SSZ.D049.escape c rs r * v = c ^ 2`
  - Begründung: Aus dem Matching folgen das normierte Produkt 1 und das dimensionsbehaftete Produkt c².
- `SSZ.D049.matching_iff` – **PREREQUISITE_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `∀ {c rs r v : ℝ},
  0 < c → 0 < rs → rs < r → 0 < v → (SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r ↔ v = SSZ.D049.fall c rs r)`
  - Begründung: Für den positiven Zweig ist das Matching äquivalent zur vorausgesetzten Wurzelformel.
- `SSZ.D049.product` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `∀ {rs r : ℝ}, 0 < rs → 0 < r → ∀ (c : ℝ), SSZ.D049.escape c rs r * SSZ.D049.fall c rs r = c ^ 2`
  - Begründung: Das Produkt folgt unmittelbar aus den expliziten Geschwindigkeiten.

## D049-C024 (D049)

Aussage: Zahlenwerte: bei r = 2rs verschiebt sich die Linie auf ~172 nm, bei r ≈ 1.1rs auf ~403 nm (violett); für r → rs gilt z → ∞.

Status NUMERICAL_ONLY, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `SSZ.D049.text_wavelengths` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Tabellenkontrolle`)
  - Typ: `|121.567 * SSZ.D049.factor 2 - 172| < 0.5 ∧ |121.567 * SSZ.D049.factor 1.1 - 403| < 0.5`
  - Begründung: Bei den exakten Quotienten 2 und 1.1 liegen die Wellenlängen weniger als 0.5 nm von 172 bzw. 403 nm entfernt.
- `SSZ.D049.nearest_rows` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Tabellenkontrolle`)
  - Typ: `SSZ.D049.rowBounds 10 5409e-5 128.143 ∧
  SSZ.D049.rowBounds 5 0.11803 135.916 ∧
    SSZ.D049.rowBounds 3 0.22474 148.889 ∧
      SSZ.D049.rowBounds 2 0.41421 171.922 ∧
        SSZ.D049.rowBounds 1.5 0.73205 210.560 ∧
          SSZ.D049.rowBounds 1.2 1.44949 297.777 ∧ SSZ.D049.rowBounds 1.1 2.31662 403.192`
  - Begründung: Strikte Rundungsintervalle für sieben Wertepaare der Formel mit λ₀ = 121.567 nm.
- `SSZ.D049.printed_z_discrepancies` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/Tabellenkontrolle`)
  - Typ: `5e-6 < 0.22475 - (SSZ.D049.factor 3 - 1) ∧ 5e-6 < 2.31663 - (SSZ.D049.factor 1.1 - 1)`
  - Begründung: Bei 3 und 1.1 liegen die gedruckten z-Werte mehr als eine halbe letzte Einheit über der Formel.

## D049-C033 (D049)

Aussage: Schlusswiederholung der Dualität: v_esc·v_fall = c² verbindet die Newtonsche Fluchtgeschwindigkeit, die GR-Rotverschiebung und γ_s.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `SSZ.D049.product_of_matching` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Originale/DualVelocities`)
  - Typ: `∀ {c rs r v : ℝ},
  0 < c → 0 < rs → rs < r → 0 < v → SSZ.D049.gammaS c v = SSZ.D049.gammaGR rs r → SSZ.D049.escape c rs r * v = c ^ 2`
  - Begründung: Unter dem Matching folgt die Produktgleichung. Die physikalische Gültigkeit des Matchings bleibt offen.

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

## D075-C003 (D075)

Aussage: Abstract-Behauptung: Ein Vierzyklus hat drei relative Freiheitsgrade (vier Labels minus Zentrierung), erzwingt aber weder einen dreidimensionalen physikalischen Raum noch eine tetraedrische Geometrie. Inhaltliche Ausarbeitung in §7.1/7.2 des Manuskripts.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.centered_chart_injective` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (a b c A B C : ℝ), CarmenCore.centeredChart a b c = CarmenCore.centeredChart A B C → a = A ∧ b = B ∧ c = C`
  - Begründung: Lean führt die Injektivität der Parametrisierung (a,b,c,-a-b-c) des Summe-null-Raums, nicht die Freiheitsgradzahl selbst.
- `CarmenCore.centered_chart_surjective` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (x : Fin 4 → ℝ), ∑ i, x i = 0 → CarmenCore.centeredChart (x 0) (x 1) (x 2) = x`
  - Begründung: Lean führt die Surjektivität derselben Parametrisierung; aus beidem folgt die Dreizahl, aber kein eigener Satz zählt Freiheitsgrade.

## D075-C004 (D075)

Aussage: Abstract-Behauptung: Unter Zusatzinvarianz gegenüber einem zweiten unabhängigen Zyklus wählt die zentrierte Gram-Familie den regulären Simplex (p=q=-1/3). Ausgearbeitet in §7.3.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.two_cycles_select_tetrahedron` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (p q : ℝ),
  1 + 2 * p + q = 0 →
    (∀ (a b c d : ℝ), CarmenCore.cyclicQ p q a b c d = CarmenCore.cyclicQ p q c a d b) → p = -1 / 3 ∧ q = -1 / 3`
  - Begründung: Gleicher Inhalt und gleiche Stärke: Zentrierung 1+2p+q=0 plus Invarianz unter dem zweiten Zyklus erzwingt p=q=-1/3, den regulären Simplex.

## D075-C005 (D075)

Aussage: Abstract-Behauptung: Reversibilitätsforderung an die relative Transformation selektiert bedingt (D>0) die Lorentz-Uhrenrate D=√(1-β²) und das kollineare Kompositionsgesetz. Ausgearbeitet in §6.

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.positive_reversible_rate` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ),
  0 < D → (∀ (x : ℝ × ℝ), CarmenCore.relativeTransfer β D (CarmenCore.relativeTransfer (-β) D x) = x) → D = √(1 - β ^ 2)`
  - Begründung: Positive Rate plus Reversibilität erzwingt D=√(1-β²) - die selektierte Lorentz-Uhrenrate, gleiche Stärke.
- `CarmenCore.transfer_reversibility_iff` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ),
  D ≠ 0 →
    ((∀ (x : ℝ × ℝ), CarmenCore.relativeTransfer β D (CarmenCore.relativeTransfer (-β) D x) = x) ↔ D ^ 2 = 1 - β ^ 2)`
  - Begründung: Äquivalenz von Reversibilität und D²=1-β², gleiche Stärke wie der bedingte Selektionssatz.
- `CarmenCore.relative_composition` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b D E : ℝ),
  D ≠ 0 →
    E ≠ 0 →
      1 + a * b ≠ 0 →
        ∀ (x : ℝ × ℝ),
          CarmenCore.relativeTransfer a D (CarmenCore.relativeTransfer b E x) =
            CarmenCore.relativeTransfer ((a + b) / (1 + a * b)) (D * E / (1 + a * b)) x`
  - Begründung: Kompositionsgesetz der Transferfamilie mit Parameter (a+b)/(1+ab) und Rate DE/(1+ab) - das kollineare Kompositionsgesetz.

## D075-C006 (D075)

Aussage: Abstract-Behauptung: Vierteldrehungsoperator und Transferfamilie haben keine gemeinsame nichttriviale feste symmetrische Bilinearform. Ausgearbeitet als Ausschlusssatz in §6.3 mit Schritt-für-Schritt-Beweis.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.no_common_nonzero_form` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b d β D : ℝ),
  D ≠ 0 →
    β ≠ 0 →
      (∀ (x : ℝ × ℝ), CarmenCore.qform a b d (CarmenCore.quarter x) = CarmenCore.qform a b d x) →
        (∀ (x : ℝ × ℝ), CarmenCore.qform a b d (CarmenCore.relativeTransfer β D x) = CarmenCore.qform a b d x) →
          a = 0 ∧ b = 0 ∧ d = 0`
  - Begründung: Gleiche Hypothesen (J-Invarianz, M-Invarianz, β≠0, D≠0) und gleiche Konklusion a=b=d=0: gleicher Inhalt, gleiche Stärke.

## D075-C018 (D075)

Aussage: Für j_n=n mod 4 und θ_n=nπ/2 gilt j_{n+4}=j_n und θ_{n+4}-θ_n=2π (Periodizität der Viertelphasen).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.phase_period` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (n : ℕ), CarmenCore.phase (n + 4) = CarmenCore.phase n`
  - Begründung: phase n = n % 4, Satz phase (n+4) = phase n: gleicher Inhalt, gleiche Stärke.
- `CarmenCore.full_angle` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (n : ℕ), CarmenCore.angle (n + 4) - CarmenCore.angle n = 2 * Real.pi`
  - Begründung: angle n = n·π/2, Satz angle (n+4) - angle n = 2π: gleicher Inhalt, gleiche Stärke.

## D075-C019 (D075)

Aussage: Vier ist der kleinste positive Index n mit j_n=j_0=0 (kleinster positiver Rückkehrindex des Zyklus).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.phase_first_return` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (n : ℕ), 0 < n → CarmenCore.phase n = 0 → 4 ≤ n`
  - Begründung: 0<n und phase n=0 erzwingen 4≤n: die Minimalschranke, gleicher Inhalt.
- `CarmenCore.phase_period` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (n : ℕ), CarmenCore.phase (n + 4) = CarmenCore.phase n`
  - Begründung: phase 4 = phase 0 liefert die Erreichbarkeit von 4; zusammen mit phase_first_return genau die Manuskriptaussage.

## D075-C021 (D075)

Aussage: Für jede Zykluslänge m>0 gilt (n+m) mod m = n mod m - die zyklische Struktur existiert für beliebige m, nicht nur für vier Phasen.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.arbitrary_cycle` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (m n : ℕ), (n + m) % m = n % m`
  - Begründung: ∀ m n : ℕ, (n+m) % m = n % m: gleicher Inhalt, gleiche Stärke.

## D075-C022 (D075)

Aussage: Keine Funktion allein des Phasenlabels j_n kann als Funktion des Ereignisindex n streng monoton sein, denn F(j_0)=F(j_4) mit j_0=j_4=0, obwohl 0<4.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.phase_only_not_strict_clock` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (F : ℕ → ℝ), ¬StrictMono fun n => F (CarmenCore.phase n)`
  - Begründung: ∀ F : ℕ→ℝ, ¬StrictMono (fun n => F (phase n)): gleicher Inhalt und gleiche Stärke - keine Komposition mit dem Phasenlabel ist streng monoton.
- `CarmenCore.phase_not_injective` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `¬Function.Injective CarmenCore.phase`
  - Begründung: Die Nichtinjektivität von phase ist der im Manuskript mit F(j_0)=F(j_4) benannte Zwischenschritt; Lean führt ihn als eigenen Satz.

## D075-C023 (D075)

Aussage: Dieselben vier Übergänge ergeben bei positiven Übergangsdauern a≠b die verschiedenen Gesamtduern 4a und 4b.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.four_phase_does_not_fix_duration` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (a b : ℝ), 0 < a → 0 < b → a ≠ b → 0 < 4 * a ∧ 0 < 4 * b ∧ 4 * a ≠ 4 * b`
  - Begründung: ∀ a b, 0<a → 0<b → a≠b → 0<4a ∧ 0<4b ∧ 4a≠4b: gleicher Inhalt, gleiche Stärke.

## D075-C025 (D075)

Aussage: Definition des goldenen Schnitts φ=(1+√5)/2 mit φ>1; die zugehörige Identität φ²=φ+1 wird als eigener Satz gesondert erfasst (D075-C026).

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.golden` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 58)`
  - Begründung: def golden := (1 + sqrt 5)/2 - dasselbe Objekt, dieselbe Weise.
- `CarmenCore.golden_gt_one` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `1 < CarmenCore.golden`
  - Begründung: 1 < golden: die im Manuskript mitdefinierte Eigenschaft φ>1.
- `CarmenCore.golden_pos` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `0 < CarmenCore.golden`
  - Begründung: 0 < golden: Positivität als Teil der Wohldefiniertheit.

## D075-C026 (D075)

Aussage: Der goldene Schnitt erfüllt φ²=φ+1.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.golden_sq` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `CarmenCore.golden ^ 2 = CarmenCore.golden + 1`
  - Begründung: golden^2 = golden + 1: exakt dieselbe Identität für dasselbe Objekt.

## D075-C027 (D075)

Aussage: Definition der rekursiven Skalierungsfamilie: R_n = R_0·φ^n für R_0>0 mit Einsschritt-Rekursion R_{n+1}=φ·R_n (nach der Entfaltungsarbeit).

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.growth` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 59)`
  - Begründung: def growth R n = R * golden^n - dasselbe Objekt, dieselbe Weise.
- `CarmenCore.growth_step` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (R : ℝ) (n : ℕ), CarmenCore.growth R (n + 1) = CarmenCore.golden * CarmenCore.growth R n`
  - Begründung: growth R (n+1) = golden * growth R n: die Einsschritt-Rekursion, gleiche Stärke.

## D075-C028 (D075)

Aussage: Die Skalierungsfamilie erfüllt die Fibonacci-Identität R_{n+2}=R_{n+1}+R_n.

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.growth_fibonacci` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (R : ℝ) (n : ℕ), CarmenCore.growth R (n + 2) = CarmenCore.growth R (n + 1) + CarmenCore.growth R n`
  - Begründung: growth R (n+2) = growth R (n+1) + growth R n: gleicher Inhalt, gleiche Stärke.

## D075-C029 (D075)

Aussage: Die Skalierungsfamilie erfüllt R_{n+4}=φ⁴·R_n (die Nebenform (3φ+2)R_n wird als eigene Aussage erfasst, D075-C030).

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.growth_cycle` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (R : ℝ) (n : ℕ), CarmenCore.growth R (n + 4) = CarmenCore.golden ^ 4 * CarmenCore.growth R n`
  - Begründung: growth R (n+4) = golden^4 * growth R n: gleicher Inhalt, gleiche Stärke für die Kopfgleichung.

## D075-C030 (D075)

Aussage: Nebenform der Viertel-Identität: φ⁴ = 3φ+2, also R_{n+4}=(3φ+2)R_n.

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.golden_sq` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `CarmenCore.golden ^ 2 = CarmenCore.golden + 1`
  - Begründung: Lean führt die Grundidentität golden²=golden+1; die Auflösung zu φ⁴=3φ+2 ist als eigener Satz nicht vorhanden.

## D075-C031 (D075)

Aussage: Korollar: Die positive Skalierungsfamilie wächst strikt (R_{n+1}>R_n); die volle Phase kehrt dabei wieder (schon in D075-C018 erfasst).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.growth_strict_step` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (R : ℝ), 0 < R → ∀ (n : ℕ), CarmenCore.growth R n < CarmenCore.growth R (n + 1)`
  - Begründung: growth R n < growth R (n+1) für 0<R: gleicher Inhalt, gleiche Stärke.
- `CarmenCore.growth_state_not_periodic` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (R : ℝ), 0 < R → ∀ (n : ℕ), CarmenCore.growth R n < CarmenCore.growth R (n + 4)`
  - Begründung: growth R n < growth R (n+4): das strikte Wachstum gerade über den Vierzyklus hinweg - die Pointe des Manuskriptsatzes (die Phase kehrt wieder, die Skalierung nicht).

## D075-C032 (D075)

Aussage: Umkehrsatz: Erfüllt die geometrische Familie R_n=R_0·g^n mit g>0, R_0≠0 die Fibonacci-Bedingung R_2=R_1+R_0, dann folgt g²-g-1=0, und die einzige positive Wurzel ist g=φ.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.fibonacci_ratio_selects_golden` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (g : ℝ), 0 < g → ∀ (R : ℝ), R ≠ 0 → R * g ^ 2 = R * g + R → g = CarmenCore.golden`
  - Begründung: 0<g, R≠0, R·g²=R·g+R ⟹ g=golden: die volle Umkehrimplikation in gleicher Stärke.
- `CarmenCore.golden_unique_positive` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (g : ℝ), 0 < g → g ^ 2 = g + 1 → g = CarmenCore.golden`
  - Begründung: 0<g und g²=g+1 ⟹ g=golden: der im Manuskript fehlende Schlussschritt als eigener Satz.

## D075-C034 (D075)

Aussage: Definition der kontinuierlichen Darstellung R(θ)=R_0·exp((2θ/π)·log φ) mit der umgekehrten Lesart log_φ(R(θ)/R_0)=2θ/π.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.spiral` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 12)`
  - Begründung: def spiral R θ = R * exp((2θ/π)·log golden): dasselbe Objekt, dieselbe Weise.
- `CarmenCore.spiral_log_index` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (R θ : ℝ), R ≠ 0 → Real.log (CarmenCore.spiral R θ / R) = 2 * θ / Real.pi * Real.log CarmenCore.golden`
  - Begründung: log(spiral R θ / R) = (2θ/π)·log golden: die Umkehrlesart, inhaltsgleich zur log_φ-Form.

## D075-C035 (D075)

Aussage: Die kontinuierliche Darstellung interpoliert die diskrete Skalierung (R(θ_n)=R_n) und erfüllt R(θ+π/2)=φ·R(θ) sowie R(θ+2π)=φ⁴·R(θ).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.spiral_quarter` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (R θ : ℝ), CarmenCore.spiral R (θ + Real.pi / 2) = CarmenCore.golden * CarmenCore.spiral R θ`
  - Begründung: spiral R (θ+π/2) = golden·spiral R θ: gleicher Inhalt, gleiche Stärke.
- `CarmenCore.spiral_full_turn` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (R θ : ℝ), CarmenCore.spiral R (θ + 2 * Real.pi) = CarmenCore.golden ^ 4 * CarmenCore.spiral R θ`
  - Begründung: spiral R (θ+2π) = golden^4·spiral R θ: gleicher Inhalt, gleiche Stärke.
- `CarmenCore.spiral_discrete` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (R : ℝ) (n : ℕ), CarmenCore.spiral R (CarmenCore.angle n) = CarmenCore.growth R n`
  - Begründung: spiral R (angle n) = growth R n: die Interpolation der diskreten Familie, gleiche Stärke.

## D075-C036 (D075)

Aussage: Der mathematische Wert π ist ungleich 2φ (π≠2φ).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.pi_lt_two_golden` – **STRONGER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `Real.pi < 2 * CarmenCore.golden`
  - Begründung: Lean beweist die stärkere Ungleichung π<2φ; die bloße Verschiedenheit ist als schwächere Aussage nicht eigens geführt.
- `CarmenCore.pi_not_two_golden_under_bound` – **STRONGER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `Real.pi < 22 / 7 → Real.pi < 2 * CarmenCore.golden`
  - Begründung: Bedingt an π<22/7 folgt π<2φ - ebenfalls stärker als die behauptete Verschiedenheit.

## D075-C039 (D075)

Aussage: Definitionen: Vierteldrehungsmatrix J=((0,-1),(1,0)) und Entfaltungsoperator U=φ·J.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.quarter` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 9)`
  - Begründung: quarter x = (-x.2, x.1): derselbe Operator wie die Matrix J, dargestellt als Abbildung auf ℝ² statt als Matrix.
- `CarmenCore.goldQuarter` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 10)`
  - Begründung: goldQuarter x = (-golden·x.2, golden·x.1): derselbe Operator wie U=φJ.

## D075-C040 (D075)

Aussage: Durch direkte Multiplikation: J²=-I und J⁴=I (das allgemeine Potenzgesetz U^n=φ^nJ^n wird als eigene Aussage erfasst, D075-C041).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.quarter_squared` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ), CarmenCore.quarter (CarmenCore.quarter x) = (-x.1, -x.2)`
  - Begründung: quarter (quarter x) = (-x.1, -x.2): J² wirkt als -I, gleicher Inhalt in Abbildungsform.
- `CarmenCore.quarter_fourth` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ), CarmenCore.quarter (CarmenCore.quarter (CarmenCore.quarter (CarmenCore.quarter x))) = x`
  - Begründung: vierfache Anwendung gibt x zurück: J⁴=I, gleicher Inhalt in Abbildungsform.

## D075-C041 (D075)

Aussage: Allgemeines Potenzgesetz U^n = φ^n·J^n für alle n∈ℕ.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.gold_quarter_fourth` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ),
  CarmenCore.goldQuarter (CarmenCore.goldQuarter (CarmenCore.goldQuarter (CarmenCore.goldQuarter x))) =
    (CarmenCore.golden ^ 4 * x.1, CarmenCore.golden ^ 4 * x.2)`
  - Begründung: Lean führt nur den Fall n=4 (goldQuarter⁴ = φ⁴·id); das allgemeine n fehlt.

## D075-C042 (D075)

Aussage: Insbesondere gilt U⁴=φ⁴·I (die Angaben det U=φ² und U^T U=φ²I werden als eigene Aussagen erfasst, D075-C043/C044).

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.gold_quarter_fourth` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ),
  CarmenCore.goldQuarter (CarmenCore.goldQuarter (CarmenCore.goldQuarter (CarmenCore.goldQuarter x))) =
    (CarmenCore.golden ^ 4 * x.1, CarmenCore.golden ^ 4 * x.2)`
  - Begründung: goldQuarter⁴ x = (golden^4·x.1, golden^4·x.2): U⁴=φ⁴·id, gleicher Inhalt in Abbildungsform.

## D075-C044 (D075)

Aussage: U erfüllt U^T U = φ²·I (Skalierung des euklidischen Normquadrats um φ²).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.gold_quarter_norm` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ),
  (CarmenCore.goldQuarter x).1 ^ 2 + (CarmenCore.goldQuarter x).2 ^ 2 = CarmenCore.golden ^ 2 * (x.1 ^ 2 + x.2 ^ 2)`
  - Begründung: |goldQuarter x|² = golden²·|x|² ∀x: als quadratische Form genau die Aussage U^T U=φ²I, gleicher Inhalt.

## D075-C046 (D075)

Aussage: Der Entfaltungsoperator U=φJ ist invertierbar.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.quarter_fourth` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ), CarmenCore.quarter (CarmenCore.quarter (CarmenCore.quarter (CarmenCore.quarter x))) = x`
  - Begründung: Lean führt J⁴=id, also die Invertierbarkeit des J-Anteils, aber nicht den Satz „U ist invertierbar“.
- `CarmenCore.gold_quarter_fourth` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ),
  CarmenCore.goldQuarter (CarmenCore.goldQuarter (CarmenCore.goldQuarter (CarmenCore.goldQuarter x))) =
    (CarmenCore.golden ^ 4 * x.1, CarmenCore.golden ^ 4 * x.2)`
  - Begründung: U⁴=φ⁴·id liefert die Inverse U³/φ⁴ - der Schritt wird weder im Manuskript noch als Lean-Satz ausgeführt.

## D075-C049 (D075)

Aussage: Definitionen: N_eff=Σℓ_j, S=N_eff/4, Ξ=S-1, D=4/N_eff.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.latency` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 15)`
  - Begründung: latency a b c d = a+b+c+d: N_eff als Summe der vier Latenzen.
- `CarmenCore.segmentFactor` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 12)`
  - Begründung: segmentFactor N = N/4: der relative Segmentierungsfaktor S.
- `CarmenCore.xi` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 14)`
  - Begründung: xi N = segmentFactor N - 1: der Überschuss Ξ.
- `CarmenCore.clockRate` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 13)`
  - Begründung: clockRate N = 4/N: die Uhrenrate D.

## D075-C050 (D075)

Aussage: Bei Referenzdauer t_0 pro Übergang hat der Referenzzyklus die Dauer 4t_0, der latenzgewichtete Zyklus t_0·N_eff; das Verhältnis (4t_0)/(t_0·N_eff) ist D.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.operational_rate` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `∀ (t0 N : ℝ), t0 ≠ 0 → N ≠ 0 → 4 * t0 / (N * t0) = CarmenCore.clockRate N`
  - Begründung: 4·t0/(N·t0) = clockRate N für t0≠0, N≠0: gleicher Inhalt, gleiche Stärke.

## D075-C051 (D075)

Aussage: Die Definition lässt reelle (nicht notwendig ganzzahlige) effektive Segmentzahlen zu und erhält die vier Phasenlabels.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.noninteger_effective_count` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `CarmenCore.latency 1 1 1 (1 / 2) = 7 / 2`
  - Begründung: Lean führt nur das konkrete Beispiel latency 1 1 1 (1/2) = 7/2; die allgemeine Aussage ist nicht formalisiert.

## D075-C053 (D075)

Aussage: Aus der einen Summe N_eff sind die vier Latenzen ℓ_j nicht eindeutig rekonstruierbar.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.same_latency_different_phases` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `CarmenCore.latency 1 1 1 1 = CarmenCore.latency (1 / 2) (3 / 2) 1 1 ∧ 1 ≠ 1 / 2`
  - Begründung: latency 1 1 1 1 = latency (1/2)(3/2) 1 1 und 1≠1/2: Existenz zweier verschiedener Quadrupel mit gleicher Summe - exakt der behauptete Gehalt.

## D075-C055 (D075)

Aussage: Bedingte Definitionen: f_struct=f_0·S und f_clock=f_0/S; ihr Produkt ist f_0² (letzte Gleichung durch Einsetzen, reine Buchführung).

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.structuralFrequency` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 59)`
  - Begründung: structuralFrequency f0 N = f0·N/4 = f0·S: dieselbe Definition.
- `CarmenCore.coordinateClockFrequency` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 60)`
  - Begründung: coordinateClockFrequency f0 N = f0·clockRate N = f0/S: dieselbe Definition.
- `CarmenCore.structural_clock_product` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `∀ (f0 N : ℝ), N ≠ 0 → CarmenCore.structuralFrequency f0 N * CarmenCore.coordinateClockFrequency f0 N = f0 ^ 2`
  - Begründung: Produkt der beiden Frequenzen = f0²: die mitdefinierte Produktgleichung, gleiche Stärke.

## D075-C056 (D075)

Aussage: Bezeichneten f_struct und f_clock dieselbe physikalische Frequenz, so folgte S²=1 und wegen S>0 zwingend N_eff=4.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.same_frequency_forces_reference` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `∀ (f0 N : ℝ), 0 < f0 → 0 < N → CarmenCore.structuralFrequency f0 N = CarmenCore.coordinateClockFrequency f0 N → N = 4`
  - Begründung: Die tragende Implikation structuralFrequency = coordinateClockFrequency ⟹ N=4 (bei 0<f0, 0<N) ist exakt vorhanden; der Zwischenwert S²=1 wird in Lean nicht als Konjunkt geführt.

## D075-C057 (D075)

Aussage: Die Energiekonventionen E=hf und E=hfS sind bei hf≠0 nur identisch, wenn S=1.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.energy_convention_conflict` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `∀ (h f N : ℝ), h ≠ 0 → f ≠ 0 → h * f * (N / 4) = h * f → N = 4`
  - Begründung: h·f·(N/4)=h·f ⟹ N=4 bei h≠0, f≠0: da S=N_eff/4, ist die Konklusion N=4 vermöge der Definition genau S=1 - gleicher Inhalt, gleiche Stärke.

## D075-C058 (D075)

Aussage: Unter der Uhrenrelation dτ=D·dt gilt ν=f/D für ein stationäres Signal, und zwei stationäre Orte liefern ν_o/ν_e=D_e/D_o=N_o/N_e sowie f_clock,o/f_clock,e=D_o/D_e=N_e/N_o.

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.localSignalFrequency` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 61)`
  - Begründung: localSignalFrequency f N = f/clockRate N: ν=f/D als Definition, dieselbe Weise.
- `CarmenCore.stationary_signal_ratio` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (f N M : ℝ), f ≠ 0 → N ≠ 0 → M ≠ 0 → CarmenCore.localSignalFrequency f M / CarmenCore.localSignalFrequency f N = M / N`
  - Begründung: Quotient der lokalen Signalfrequenzen = M/N: die erste Quotientenidentität, gleiche Stärke.
- `CarmenCore.clock_frequency_ratio` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (f N M : ℝ),
  f ≠ 0 → N ≠ 0 → M ≠ 0 → CarmenCore.coordinateClockFrequency f M / CarmenCore.coordinateClockFrequency f N = N / M`
  - Begründung: Quotient der Koordinatenuhrfrequenzen = N/M: die zweite Quotientenidentität, gleiche Stärke.

## D075-C061 (D075)

Aussage: Bedingter No-Go-Test: Stimmt ein Retuning die Koordinatenfrequenz auf f_coord=f_0·D ab, so wird ν=f_0 konstant; vollständiges Nachstimmen löscht jede auf dieser Vergleichsdefinition beruhende Rotverschiebung aus.

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.locked_signal_no_shift` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (f D1 D2 : ℝ), D1 ≠ 0 → D2 ≠ 0 → f * D1 / D1 = f * D2 / D2`
  - Begründung: f·D1/D1 = f·D2/D2 bei D1,D2≠0: ein so nachgestimmtes Signal zeigt zwischen zwei Orten keine Verschiebung - gleicher Inhalt (Konstanz von ν=f_0), gleiche Stärke.

## D075-C063 (D075)

Aussage: Für drei positive Frequenzwerte a,b,c gilt exakt log(a/b)+log(b/c)+log(c/a)=0.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.endpoint_log_triangle` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (a b c : ℝ), 0 < a → 0 < b → 0 < c → Real.log (a / b) + Real.log (b / c) + Real.log (c / a) = 0`
  - Begründung: Real.log(a/b)+Real.log(b/c)+Real.log(c/a)=0 für 0<a,b,c: gleicher Inhalt, gleiche Stärke.

## D075-C065 (D075)

Aussage: Sind alle gerichteten Dreieckssummen null (einschließlich wiederholter Knoten), so folgt d(i,i)=0 und d(i,j)=-d(j,i).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.closed_edges_exact` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ {ι : Type} (o : ι) (d : ι → ι → ℝ), CarmenCore.triangleClosed d → CarmenCore.exactEdges d`
  - Begründung: Der Lean-Beweis von closed_edges_exact leitet d i i=0 und d j i=-d i j als Zwischenschritte (linarith), führt sie aber nicht als eigene Sätze.

## D075-C066 (D075)

Aussage: Sind alle gerichteten Dreieckssummen null, so existiert (mit Anker o) ein Potential p mit p(i)=d(i,o) und d(i,j)=p(i)-p(j) für alle i,j.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.closed_edges_exact` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ {ι : Type} (o : ι) (d : ι → ι → ℝ), CarmenCore.triangleClosed d → CarmenCore.exactEdges d`
  - Begründung: triangleClosed d ⟹ exactEdges d mit Potential p i = d i o: dieselbe Konstruktion mit demselben Anker, gleicher Inhalt und Stärke.

## D075-C067 (D075)

Aussage: Umgekehrt verschwinden für eine Potentialform d(i,j)=p(i)-p(j) alle Dreieckssummen (Teleskopieren).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.exact_edges_closed` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ {ι : Type} (d : ι → ι → ℝ), CarmenCore.exactEdges d → CarmenCore.triangleClosed d`
  - Begründung: exactEdges d ⟹ triangleClosed d: gleicher Inhalt, gleiche Stärke.

## D075-C068 (D075)

Aussage: Die Eichtransformation d(i,j)↦d(i,j)+u(i)-u(j) ändert keine Schleifensumme.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.triangle_gauge_invariant` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (ab bc ca pa pb pc : ℝ), ab + pa - pb + (bc + pb - pc) + (ca + pc - pa) = ab + bc + ca`
  - Begründung: (ab+pa-pb)+(bc+pb-pc)+(ca+pc-pa)=ab+bc+ca: die Schleifensumme der geeichten Kanten ist unverändert, gleicher Inhalt und Stärke.

## D075-C069 (D075)

Aussage: Behauptung (mathematischer Kern): Ein nicht verschwindendes Residuum zeigt Nichtintegrabilität der spezifizierten Vergleichsdaten, d.h. es existiert kein Potential p mit d(i,j)=p(i)-p(j).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.edge_residual_obstruction` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ {ι : Type} (d : ι → ι → ℝ) (i j k : ι), d i j + d j k + d k i ≠ 0 → ¬CarmenCore.exactEdges d`
  - Begründung: d i j + d j k + d k i ≠ 0 ⟹ ¬exactEdges d: exakt die Aussage, gleicher Inhalt und Stärke.

## D075-C071 (D075)

Aussage: Definition des Produktmodells: D(x,y)=1/(S_in(x)·S_out(y)).

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.totalRate` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Factorization`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 12)`
  - Begründung: totalRate i o = 1/(i·o): dasselbe Objekt, dieselbe Weise (innere und äußere Faktoren als Multiplikanden).

## D075-C072 (D075)

Aussage: Eine einzelne Rate kann die Faktoren nicht trennen: (S_in,S_out)↦(kS_in,S_out/k) mit k>0 lässt D=1/(S_in·S_out) unverändert.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.total_rate_degeneracy` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Factorization`)
  - Typ: `∀ (i o k : ℝ), i ≠ 0 → o ≠ 0 → k ≠ 0 → CarmenCore.totalRate (k * i) (o / k) = CarmenCore.totalRate i o`
  - Begründung: totalRate (k·i) (o/k) = totalRate i o für i,o,k≠0: gleicher Inhalt, gleiche Stärke.

## D075-C073 (D075)

Aussage: Rechteckkriterium: Für positive D ist D(x,y)D(x_0,y_0)=D(x,y_0)D(x_0,y) für alle x,y notwendig und hinreichend für Rang-eins-Separabilität D=a(x)b(y).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.rectangle_factorization` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Factorization`)
  - Typ: `∀ {ι κ : Type} (i0 : ι) (j0 : κ) (D : ι → κ → ℝ),
  D i0 j0 ≠ 0 → (∀ (i : ι) (j : κ), D i j * D i0 j0 = D i j0 * D i0 j) → ∃ a b, ∀ (i : ι) (j : κ), D i j = a i * b j`
  - Begründung: Rechteckbedingung plus D i0 j0≠0 ⟹ Faktorisierung D i j=a i·b j: die Rückrichtung, gleicher Inhalt und Stärke.
- `CarmenCore.factorization_rectangle` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Factorization`)
  - Typ: `∀ {ι κ : Type} (D : ι → κ → ℝ),
  (∃ a b, ∀ (i : ι) (j : κ), D i j = a i * b j) → ∀ (i k : ι) (j l : κ), D i j * D k l = D i l * D k j`
  - Begründung: Faktorisierung ⟹ Rechteckidentität: die Hinrichtung, gleicher Inhalt und Stärke.

## D075-C074 (D075)

Aussage: Ein normierter Referenzwert beseitigt die Skalierungsfreiheit der Faktorisierung (a,b durch a/k, k·b).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.factorization_unique_normalized` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Factorization`)
  - Typ: `∀ {ι κ : Type} (i0 : ι) (a a' : ι → ℝ) (b b' : κ → ℝ) (j0 : κ),
  a i0 = 1 → a' i0 = 1 → b j0 ≠ 0 → (∀ (i : ι) (j : κ), a i * b j = a' i * b' j) → a = a' ∧ b = b'`
  - Begründung: a i0=1, a'i0=1, b j0≠0 und gleiche Produkte ⟹ a=a', b=b': genau die behauptete Eindeutigkeit unter Normierung, gleiche Stärke.

## D075-C076 (D075)

Aussage: Definitionen im idealisierten Führungsmodell: T_0=L/c sowie gegenläufige Umlaufzeiten T_+=T_0/(1-β) und T_-=T_0/(1+β) für konstantes β=v/c mit |β|<1.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.plusTime` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 12)`
  - Begründung: plusTime T b = T/(1-b): dieselbe Definition für T_+.
- `CarmenCore.minusTime` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 13)`
  - Begründung: minusTime T b = T/(1+b): dieselbe Definition für T_-.

## D075-C077 (D075)

Aussage: Gerade Anteile der Laufzeiten: (T_++T_-)/(2T_0)=1/(1-β²) und (T_+-T_-)/(2T_0)=β/(1-β²).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.sagnac_sum` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (T b : ℝ), 1 - b ≠ 0 → 1 + b ≠ 0 → CarmenCore.plusTime T b + CarmenCore.minusTime T b = 2 * T / (1 - b ^ 2)`
  - Begründung: plusTime+minusTime = 2T/(1-b²): erste Identität nach Division durch 2T_0, gleicher Inhalt und Stärke.
- `CarmenCore.sagnac_difference` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (T b : ℝ), 1 - b ≠ 0 → 1 + b ≠ 0 → CarmenCore.plusTime T b - CarmenCore.minusTime T b = 2 * T * b / (1 - b ^ 2)`
  - Begründung: plusTime−minusTime = 2Tb/(1-b²): zweite Identität nach Division durch 2T_0, gleicher Inhalt und Stärke.

## D075-C078 (D075)

Aussage: Normierte Differenz: (T_+-T_-)/(T_++T_-)=β.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.sagnac_normalized` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (T b : ℝ),
  T ≠ 0 →
    1 - b ≠ 0 →
      1 + b ≠ 0 →
        (CarmenCore.plusTime T b - CarmenCore.minusTime T b) / (CarmenCore.plusTime T b + CarmenCore.minusTime T b) = b`
  - Begründung: (plusTime-minusTime)/(plusTime+minusTime)=b bei T≠0: gleicher Inhalt, gleiche Stärke.

## D075-C079 (D075)

Aussage: Geometrisches Mittel der Umlaufzeiten: √(T_+·T_-)/T_0 = 1/√(1-β²) - die Lorentzform.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.clock_pair_product` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ),
  1 - β ≠ 0 → 1 + β ≠ 0 → CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D = D ^ 2 * T ^ 2 / (1 - β ^ 2)`
  - Begründung: Lean führt mit D=1 genau das Quadrat der Aussage (clockPlus·clockMinus = T²/(1-β²)); die Wurzelziehung fehlt als eigener Satz.

## D075-C081 (D075)

Aussage: Die geometrische Reihe besitzt den exakten Rest β^n/(1-β) nach den ersten n Termen; für |β|<1 verschwindet der Rest (gegen Null konvergiert).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.geometric_series_limit_error` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (T b : ℝ) (n : ℕ), 1 - b ≠ 0 → T / (1 - b) - T * ∑ j ∈ Finset.range n, b ^ j = T * b ^ n / (1 - b)`
  - Begründung: T/(1-β) − T·Σ_{j<n}β^j = T·β^n/(1-β): der exakte Rest nach n Termen, gleicher Inhalt und Stärke.
- `CarmenCore.geometric_remainder_tends_zero` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (T β : ℝ), |β| < 1 → Filter.Tendsto (fun n => T / (1 - β) - T * ∑ j ∈ Finset.range n, β ^ j) Filter.atTop (nhds 0)`
  - Begründung: Für |β|<1 konvergiert die Restfolge gegen 0: die Verschwindensbehauptung, gleiche Stärke.
- `CarmenCore.geometric_remainder` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (b : ℝ) (n : ℕ), (1 - b) * ∑ j ∈ Finset.range n, b ^ j = 1 - b ^ n`
  - Begründung: (1-β)·Σ_{j<n}β^j = 1-β^n: der Kern der Restformel als eigenes Lemma, aus dem der Rest durch Division folgt.

## D075-C082 (D075)

Aussage: Für L=2πR und v=ωR beträgt die Koordinatenzeitdifferenz 4πR²ω/(c²-ω²R²).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.circle_area_relation` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (R w c : ℝ),
  c ^ 2 - (w * R) ^ 2 ≠ 0 →
    2 * (2 * Real.pi * R) * (w * R) / (c ^ 2 - (w * R) ^ 2) = 4 * (Real.pi * R ^ 2) * w / (c ^ 2 - (w * R) ^ 2)`
  - Begründung: Lean führt nur die Schlussumformung 2·(2πR)(ωR)/(c²-(ωR)²) = 4πR²ω/(c²-(ωR)²); die Einsetzung von T_0 und β fehlt.

## D075-C085 (D075)

Aussage: Definition der gemessenen Detektorzeiten: τ_±=D·T_± mit einer unbekannten, während beider Läufe konstanten positiven Rate D.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.clockPlus` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 212)`
  - Begründung: clockPlus T β D = D·plusTime T β: dieselbe Definition für τ_+.
- `CarmenCore.clockMinus` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 213)`
  - Begründung: clockMinus T β D = D·minusTime T β: dieselbe Definition für τ_-.

## D075-C086 (D075)

Aussage: Inverse Rekonstruktion ohne vorausgesetzte Lorentz-Uhr: β=(τ_+-τ_-)/(τ_++τ_-) und D=2τ_+τ_-/(T_0(τ_++τ_-)).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.sagnac_detector_ratio` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (p m D : ℝ), D ≠ 0 → p + m ≠ 0 → (D * p - D * m) / (D * p + D * m) = (p - m) / (p + m)`
  - Begründung: (D·p−D·m)/(D·p+D·m)=(p−m)/(p+m): die D-Elimination in der ersten Formel, gleicher Inhalt und Stärke.
- `CarmenCore.clock_pair_inverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ),
  T ≠ 0 →
    D ≠ 0 →
      1 - β ≠ 0 →
        1 + β ≠ 0 →
          2 * CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D /
              (T * (CarmenCore.clockPlus T β D + CarmenCore.clockMinus T β D)) =
            D`
  - Begründung: 2·clockPlus·clockMinus/(T·(clockPlus+clockMinus))=D: exakt die zweite Formel, gleicher Inhalt und Stärke.

## D075-C088 (D075)

Aussage: Für zwei positive Messzeiten und bekanntes T_0>0 ist |β|<1 automatisch, und Einsetzen der rekonstruierten Werte reproduziert beide Zeiten.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_inverse_sublight` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (r : ℝ), 0 < r → |CarmenCore.chartInverse r| < 1`
  - Begründung: Lean beweist |chartInverse r|<1 für r>0 - die Ungleichungsseite in anderer Notation.
- `CarmenCore.chart_measured_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (p m : ℝ), 0 < p → 0 < m → CarmenCore.chartInverse (p / m) = (p - m) / (p + m)`
  - Begründung: chartInverse(p/m)=(p−m)/(p+m) für p,m>0 - die β-Formel der Messzeiten.
- `CarmenCore.chart_reconstruct_common_scale` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (p m : ℝ),
  0 < p → 0 < m → 2 * p * m / (p + m) / (1 - (p - m) / (p + m)) = p ∧ 2 * p * m / (p + m) / (1 + (p - m) / (p + m)) = m`
  - Begründung: Die rekonstruierte gemeinsame Skala reproduziert p und m - die Reproduktionsseite in Chart-Notation.

## D075-C091 (D075)

Aussage: Es gilt P=D²/(1-β²), und P=1 gilt genau dann, wenn D²=1-β².

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.clock_pair_product` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ),
  1 - β ≠ 0 → 1 + β ≠ 0 → CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D = D ^ 2 * T ^ 2 / (1 - β ^ 2)`
  - Begründung: clockPlus·clockMinus = D²T²/(1-β²): die Produktformel, aus der P durch Division folgt - gleicher Inhalt.
- `CarmenCore.clock_pair_nulltest_iff` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ), T ≠ 0 → |β| < 1 → (CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D = T ^ 2 ↔ D ^ 2 = 1 - β ^ 2)`
  - Begründung: clockPlus·clockMinus = T² ⟺ D²=1-β² bei T≠0: exakt die P=1-Äquivalenz, gleiche Stärke.

## D075-C092 (D075)

Aussage: Korollar: Bei D>0 wählt die Bedingung P=1 (äquivalent D²=1-β²) eindeutig die relativistische Uhrenrate D=√(1-β²).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.clock_pair_nulltest_iff` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ), T ≠ 0 → |β| < 1 → (CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D = T ^ 2 ↔ D ^ 2 = 1 - β ^ 2)`
  - Begründung: liefert die Äquivalenz D²=1-β², aber nicht die Wurzelauswahl.
- `CarmenCore.positive_reversible_rate` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ),
  0 < D → (∀ (x : ℝ × ℝ), CarmenCore.relativeTransfer β D (CarmenCore.relativeTransfer (-β) D x) = x) → D = √(1 - β ^ 2)`
  - Begründung: führt dieselbe Wurzelauswahl im Transferkontext (0<D und Reversibilität ⟹ D=√(1-β²)), nicht für den Nulltest selbst.

## D075-C093 (D075)

Aussage: Gegenmodell: Ein klassisches Signal mit derselben kinematischen Schließbedingung, aber D=1 und β=3/5, hat P=25/16 (also P≠1 trotz gleicher Laufzeitasymmetrie).

Status NUMERICAL_ONLY, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.nonrelativistic_clock_counterexample` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `CarmenCore.clockPlus 1 (3 / 5) 1 * CarmenCore.clockMinus 1 (3 / 5) 1 ≠ 1`
  - Begründung: Lean beweist clockPlus 1 (3/5) 1 · clockMinus 1 (3/5) 1 ≠ 1 - das Nicht-Eins, aber nicht den konkreten Wert 25/16.

## D075-C096 (D075)

Aussage: Definition der Transferfamilie: M_β(D)=(1/D)·((1,β),(β,1)) mit D>0 bei nichtverschwindendem Diagonalkoeffizienten.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.relativeTransfer` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 11)`
  - Begründung: relativeTransfer β D x = ((x.1+βx.2)/D, (βx.1+x.2)/D): dieselbe lineare Abbildung (1/D)((1,β),(β,1))·x, in Abbildungs- statt Matrixschreibweise.

## D075-C098 (D075)

Aussage: Matrixrechnung: JM_β(D)J^{-1}=M_{-β}(D) und M_β(D)M_{-β}(D)=(1-β²)/D²·I.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.quarter_reverses_transfer` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ) (x : ℝ × ℝ),
  CarmenCore.quarter (CarmenCore.relativeTransfer β D x) = CarmenCore.relativeTransfer (-β) D (CarmenCore.quarter x)`
  - Begründung: quarter (relativeTransfer β D x) = relativeTransfer (−β) D (quarter x): die Konjugation JM_βJ^{-1}=M_{-β} in Abbildungsform, gleicher Inhalt.
- `CarmenCore.transfer_reverse_product` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ),
  D ≠ 0 →
    ∀ (x : ℝ × ℝ),
      CarmenCore.relativeTransfer β D (CarmenCore.relativeTransfer (-β) D x) =
        ((1 - β ^ 2) / D ^ 2 * x.1, (1 - β ^ 2) / D ^ 2 * x.2)`
  - Begründung: relativeTransfer β D (relativeTransfer (−β) D x) = ((1−β²)/D²·x.1, (1−β²)/D²·x.2): das Produkt als Skalierung um (1-β²)/D², gleicher Inhalt.

## D075-C099 (D075)

Aussage: Bedingter Selektionssatz: Hebt die umgekehrte relative Transformation die ursprüngliche exakt auf (M_βM_{-β}=I), so gilt genau dann D²=1-β².

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.transfer_reversibility_iff` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ),
  D ≠ 0 →
    ((∀ (x : ℝ × ℝ), CarmenCore.relativeTransfer β D (CarmenCore.relativeTransfer (-β) D x) = x) ↔ D ^ 2 = 1 - β ^ 2)`
  - Begründung: Reversibilität ∀x ⟺ D²=1-β² bei D≠0: gleicher Inhalt, gleiche Stärke.

## D075-C100 (D075)

Aussage: Korollar: Mit D>0 folgt aus D²=1-β² die Lorentzrate D=√(1-β²), und daraus |β|<1.

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.positive_reversible_rate` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ),
  0 < D → (∀ (x : ℝ × ℝ), CarmenCore.relativeTransfer β D (CarmenCore.relativeTransfer (-β) D x) = x) → D = √(1 - β ^ 2)`
  - Begründung: 0<D und Reversibilität ⟹ D=√(1-β²): gleicher Inhalt und Stärke für den Kernteil; |β|<1 ist die unmittelbare Folgerung 1-β²=D²>0.

## D075-C101 (D075)

Aussage: Core-Invariante: Mit N_in=4/D gilt N_in²·(1-β²)=16.

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.reversible_segment_invariant` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ), D ≠ 0 → D ^ 2 = 1 - β ^ 2 → (4 / D) ^ 2 * (1 - β ^ 2) = 16`
  - Begründung: D≠0 und D²=1-β² ⟹ (4/D)²·(1-β²)=16: gleicher Inhalt, gleiche Stärke.

## D075-C102 (D075)

Aussage: Die gerichteten Eigenmoden x+y und x-y werden durch M_β(D) mit den Faktoren (1+β)/D und (1-β)/D skaliert; ihr Produkt ist genau (1-β²)/D².

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.transfer_null_coordinates` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ) (x : ℝ × ℝ),
  (CarmenCore.relativeTransfer β D x).1 + (CarmenCore.relativeTransfer β D x).2 = (1 + β) / D * (x.1 + x.2) ∧
    (CarmenCore.relativeTransfer β D x).1 - (CarmenCore.relativeTransfer β D x).2 = (1 - β) / D * (x.1 - x.2)`
  - Begründung: Summe und Differenz der Bildkomponenten = (1±β)/D·(x.1±x.2): exakt die Modenfaktoren, gleicher Inhalt und Stärke.
- `CarmenCore.directed_product_identity` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ), D ≠ 0 → (1 - β) / D * ((1 + β) / D) = (1 - β ^ 2) / D ^ 2`
  - Begründung: ((1-β)/D)·((1+β)/D)=(1-β²)/D²: das Modenprodukt, gleicher Inhalt.

## D075-C103 (D075)

Aussage: Die Reversibilitätsforderung ist äquivalent zur Reziprozität der Modenfaktoren, d.h. ((1-β)/D)·((1+β)/D)=1.

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.directed_reciprocity_iff` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ), D ≠ 0 → ((1 - β) / D * ((1 + β) / D) = 1 ↔ D ^ 2 = 1 - β ^ 2)`
  - Begründung: ((1-β)/D)((1+β)/D)=1 ⟺ D²=1-β²: zusammen mit der Reversibilitätsäquivalenz genau die behauptete Äquivalenz, gleiche Stärke.

## D075-C106 (D075)

Aussage: Kompositionsgesetz: M_a(D)·M_b(E)=M_{(a+b)/(1+ab)}(DE/(1+ab)) für Parameter a,b und positive Raten D,E mit |a|,|b|<1.

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.relative_composition` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b D E : ℝ),
  D ≠ 0 →
    E ≠ 0 →
      1 + a * b ≠ 0 →
        ∀ (x : ℝ × ℝ),
          CarmenCore.relativeTransfer a D (CarmenCore.relativeTransfer b E x) =
            CarmenCore.relativeTransfer ((a + b) / (1 + a * b)) (D * E / (1 + a * b)) x`
  - Begründung: relativeTransfer a D (relativeTransfer b E x) = relativeTransfer ((a+b)/(1+ab)) (DE/(1+ab)) x: gleicher Inhalt, gleiche Stärke.

## D075-C107 (D075)

Aussage: Begründungssatz mit eigenem Gehalt: Der Matrixzähler des Produkts M_a(D)M_b(E) hat Diagonale 1+ab und Offdiagonale a+b.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.transfer_composition_polynomial` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b x y : ℝ),
  x + b * y + a * (b * x + y) = (1 + a * b) * x + (a + b) * y ∧
    a * (x + b * y) + (b * x + y) = (a + b) * x + (1 + a * b) * y`
  - Begründung: Die beiden Koordinatengleichungen der Komposition ergeben genau die Zählerkoeffizienten (1+ab)·x+(a+b)·y: derselbe Gehalt in Koordinatenform.

## D075-C108 (D075)

Aussage: Identität: 1-((a+b)/(1+ab))² = (1-a²)(1-b²)/(1+ab)².

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.composition_radicand` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b : ℝ), 1 + a * b ≠ 0 → 1 - ((a + b) / (1 + a * b)) ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) / (1 + a * b) ^ 2`
  - Begründung: 1-((a+b)/(1+ab))²=(1-a²)(1-b²)/(1+ab)² bei 1+ab≠0: gleicher Inhalt, gleiche Stärke.

## D075-C109 (D075)

Aussage: Behauptung: Die positive reversible Familie bleibt unter Komposition abgeschlossen (neuer Parameter bleibt unterlichtschnell, neue Rate positiv-reversibel).

Status CONDITIONAL, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.velocity_add_regular` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (u v : ℝ), |u| < 1 → |v| < 1 → 0 < 1 + u * v`
  - Begründung: Lean beweist die Nennerpositivität 1+uv>0 für |u|,|v|<1 - ein Baustein; die Schranke |(a+b)/(1+ab)|<1 fehlt als Satz.

## D075-C110 (D075)

Aussage: Rapiditätsdarstellung: Mit η=artanh β nimmt M_β die Form ((cosh η, sinh η),(sinh η, cosh η)) an, und Komposition entspricht η_12=η_1+η_2.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chartEta` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 206)`
  - Begründung: chartEta b = (log(1+b)-log(1-b))/2 definiert artanh β; die cosh/sinh-Matrixform ist nicht daran angeschlossen.
- `CarmenCore.chart_ratio_composition` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (a b : ℝ),
  |a| < 1 →
    |b| < 1 →
      1 + a * b ≠ 0 →
        1 - (a + b) / (1 + a * b) ≠ 0 →
          CarmenCore.chartRatio ((a + b) / (1 + a * b)) = CarmenCore.chartRatio a * CarmenCore.chartRatio b`
  - Begründung: Die multiplikative Komposition der Rapidityitätsverhältnisse (chartRatio) entspricht der Rapiditätsaddition, aber in Ratio- statt η-Notation.
- `CarmenCore.chart_eta_exp_ratio` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → Real.exp (2 * CarmenCore.chartEta b) = CarmenCore.chartRatio b`
  - Begründung: exp(2η)=chartRatio b verbindet η und das Verhältnis; die Additivität η_12=η_1+η_2 selbst fehlt als Satz.

## D075-C112 (D075)

Aussage: Unter der reversiblen Normierung (D²=1-β²) bewahrt M_β die indefinite Form Q_L(x,y)=x²-y², d.h. M_β^T·diag(1,-1)·M_β=diag(1,-1).

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.transfer_preserves_difference` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ),
  D ≠ 0 →
    D ^ 2 = 1 - β ^ 2 →
      ∀ (x : ℝ × ℝ), CarmenCore.phaseMetric (CarmenCore.relativeTransfer β D x) = CarmenCore.phaseMetric x`
  - Begründung: phaseMetric (relativeTransfer β D x)=phaseMetric x unter D²=1-β²: Q_L-Erhaltung in Abbildungsform, gleicher Inhalt und Stärke.

## D075-C113 (D075)

Aussage: Der Vierteldrehungsoperator kehrt das Vorzeichen der indefiniten Form um: Q_L(Jx)=-Q_L(x).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.quarter_flips_difference` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ), CarmenCore.phaseMetric (CarmenCore.quarter x) = -CarmenCore.phaseMetric x`
  - Begründung: phaseMetric (quarter x) = −phaseMetric x: gleicher Inhalt, gleiche Stärke.

## D075-C115 (D075)

Aussage: Ausschlusssatz: Eine reelle symmetrische quadratische Form Q(x,y)=ax²+2bxy+dy², die zugleich unter J und unter einem nichttrivialen M_β(D) mit β≠0, D≠0 invariant ist, verschwindet identisch (a=b=d=0).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.no_common_nonzero_form` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b d β D : ℝ),
  D ≠ 0 →
    β ≠ 0 →
      (∀ (x : ℝ × ℝ), CarmenCore.qform a b d (CarmenCore.quarter x) = CarmenCore.qform a b d x) →
        (∀ (x : ℝ × ℝ), CarmenCore.qform a b d (CarmenCore.relativeTransfer β D x) = CarmenCore.qform a b d x) →
          a = 0 ∧ b = 0 ∧ d = 0`
  - Begründung: J-Invarianz und M-Invarianz einer qform mit β≠0, D≠0 ⟹ a=0, b=0, d=0: gleiche Hypothesen, gleiche Konklusion - gleicher Inhalt und Stärke.
- `CarmenCore.quarter_invariant_form` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b d : ℝ), (∀ (x : ℝ × ℝ), CarmenCore.qform a b d (CarmenCore.quarter x) = CarmenCore.qform a b d x) → a = d ∧ b = 0`
  - Begründung: Der Beweisschritt Invarianz unter J liefert a=d und b=0 ist zusätzlich als eigener Lean-Satz geführt.

## D075-C117 (D075)

Aussage: Behauptung (erster Teil): U=φJ ist eine nichtunitäre Skalierung des euklidischen Normquadrats, d.h. |Ux|²=φ²|x|² mit φ²≠1.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.gold_quarter_norm` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ),
  (CarmenCore.goldQuarter x).1 ^ 2 + (CarmenCore.goldQuarter x).2 ^ 2 = CarmenCore.golden ^ 2 * (x.1 ^ 2 + x.2 ^ 2)`
  - Begründung: |goldQuarter x|² = golden²·|x|²: gleicher Inhalt, gleiche Stärke.

## D075-C120 (D075)

Aussage: Definitionen: zentrierte Vektoren v_j=(2/√3)(e_j-¼·1) zu den vier gleichberechtigten Labels und der Summe-null-Unterraum V={x∈ℝ⁴: Σ_j x_j=0}.

Status DEFINITION, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.labelVector` – **DIFFERENT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 15)`
  - Begründung: labelVector i = (3,-1,-1,-1)-Muster = 4·(e_i-¼·1): dieselbe Richtung, aber andere Normierung als v_j (Faktor 2√3).
- `CarmenCore.centeredChart` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 35)`
  - Begründung: centeredChart a b c = ![a,b,c,-a-b-c] parametrisiert den Summe-null-Raum V; V selbst ist nicht als eigener Typ definiert.

## D075-C121 (D075)

Aussage: V wird bijektiv durch die Parametrisierung (a,b,c)↦(a,b,c,-a-b-c) beschrieben (die Dimensionsaussage wird gesondert erfasst, D075-C122).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.centered_chart_surjective` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (x : Fin 4 → ℝ), ∑ i, x i = 0 → CarmenCore.centeredChart (x 0) (x 1) (x 2) = x`
  - Begründung: Σx=0 ⟹ centeredChart (x 0) (x 1) (x 2) = x: die Surjektivität, gleicher Inhalt.
- `CarmenCore.centered_chart_injective` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (a b c A B C : ℝ), CarmenCore.centeredChart a b c = CarmenCore.centeredChart A B C → a = A ∧ b = B ∧ c = C`
  - Begründung: Gleichheit der Charts ⟹ a=A, b=B, c=C: die Injektivität, gleicher Inhalt.
- `CarmenCore.centered_chart` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (a b c : ℝ), ∑ i, CarmenCore.centeredChart a b c i = 0`
  - Begründung: Die Chart-Bilder haben Summe null: die Wohldefiniertheit der Parametrisierung als Zwischenschritt.

## D075-C123 (D075)

Aussage: Die Gram-Matrix der zentrierten Vektoren v_j hat Diagonale 1 und Nebendiagonale -1/3.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.label_gram` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (i j : Fin 4), CarmenCore.gram i j = if i = j then 1 else -1 / 3`
  - Begründung: gram i j = 1 falls i=j, sonst -1/3: genau die behaupteten Einträge der v_j-Gram-Matrix (gram ist als v_i·v_j/12-normalisierte Form definiert und stimmt wertgleich).

## D075-C125 (D075)

Aussage: Definition der Familie zyklisch symmetrischer Gram-Matrizen G(p,q) mit Zentrierungsbedingung 1+2p+q=0 (Zeilensummen null).

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.cyclicQ` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 57)`
  - Begründung: cyclicQ p q a b c d = a²+b²+c²+d²+2p(ab+bc+cd+da)+2q(ac+bd): die quadratische Form genau dieser Familie, dasselbe Objekt.
- `CarmenCore.cyclic_invariance` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (p q a b c d : ℝ), CarmenCore.cyclicQ p q a b c d = CarmenCore.cyclicQ p q b c d a`
  - Begründung: cyclicQ ist invariant unter zyklischer Verschiebung: genau die dem Manuskript zugrunde liegende zyklische Symmetrie der Familie.
- `CarmenCore.cyclic_centered` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (p a : ℝ), CarmenCore.cyclicQ p (-1 - 2 * p) a a a a = 0`
  - Begründung: cyclicQ p (-1-2p) a a a a = 0: die Zentrierungsbedingung q=-1-2p in ihrer Wirkung auf die Einsrichtung.

## D075-C126 (D075)

Aussage: Die Eigenwerte der zentrierten zyklischen Gram-Matrix lauten 0, 2+2p, 2+2p, -4p.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.cyclic_decomposition` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (p q a b c d : ℝ),
  CarmenCore.cyclicQ p q a b c d =
    (1 + 2 * p + q) / 4 * (a + b + c + d) ^ 2 + (1 - q) / 2 * ((a - c) ^ 2 + (b - d) ^ 2) +
      (1 - 2 * p + q) / 4 * (a - b + c - d) ^ 2`
  - Begründung: Die spektrale Zerlegung von cyclicQ in drei Orthogonalrichtungen (Eins-, Wechsel- und Differenzmoden) ist formalisiert; die Eigenwerte selbst als Zahlen 0, 2+2p, 2+2p, -4p werden nicht benannt.

## D075-C127 (D075)

Aussage: Hinreichungsteil: Für -1≤p≤0 ist die zentrierte zyklische Gram-Matrix positiv semidefinit (die Notwendigkeits- und Rangaussage wird gesondert erfasst, D075-C128).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.cyclic_family_nonnegative` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (p a b c d : ℝ), -1 ≤ p → p ≤ 0 → 0 ≤ CarmenCore.cyclicQ p (-1 - 2 * p) a b c d`
  - Begründung: -1≤p≤0 ⟹ cyclicQ p (-1-2p) ≥ 0 ∀a,b,c,d: exakt die Hinrichtung, gleicher Inhalt und Stärke.

## D075-C128 (D075)

Aussage: Notwendigkeits- und Rangteil: Positiv semidefinit nur für -1≤p≤0, und für -1<p<0 hat die Matrix Rang drei.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.cyclic_strict_centered` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (p a b c d : ℝ),
  -1 < p → p < 0 → a + b + c + d = 0 → a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 → 0 < CarmenCore.cyclicQ p (-1 - 2 * p) a b c d`
  - Begründung: Für -1<p<0 ist die Form auf dem Zentrum positiv für alle Nichtnullvektoren - der Rang-drei-Inhalt; die Notwendigkeitsrichtung fehlt.

## D075-C129 (D075)

Aussage: Beispiel: Bei p=0, q=-1 hat die Familie Rang zwei und realisiert einen ebenen Vierzyklus (Form (a-c)²+(b-d)²).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.cyclic_planar_countermodel` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (a b c d : ℝ), CarmenCore.cyclicQ 0 (-1) a b c d = (a - c) ^ 2 + (b - d) ^ 2`
  - Begründung: cyclicQ 0 (-1) a b c d = (a-c)²+(b-d)²: die Form ist exakt eine Summe zweier Quadrate - daraus liest sich Rang zwei und die ebenen Koordinaten direkt ab.

## D075-C130 (D075)

Aussage: Der reguläre Simplex tritt in der Familie nur als Spezialfall p=q=-1/3 auf.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.equal_pairs_select_tetrahedron` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (p q : ℝ), 1 + 2 * p + q = 0 → p = q → p = -1 / 3 ∧ q = -1 / 3`
  - Begründung: Bei gegebenem p=q und Zentrierung folgt p=q=-1/3 - die Auflösungsseite; die p=q-Erzwingung gehört zum Selektionssatz §7.3.

## D075-C131 (D075)

Aussage: Die zyklische Permutation A=(0 1 2 3) hat die Eigenwerte 1, i, -1, -i; auf V verbleiben ein zweidimensionaler Rotationsmodus und ein eindimensionaler Wechselmodus.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.cyclic_relative_mode_action` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b c d : ℝ), (b - d, c - a, b - c + d - a) = (b - d, -(a - c), -(a - b + c - d))`
  - Begründung: Die Aktion auf den Relativkoordinaten (a-c, b-d, a-b+c-d) ist formalisiert - die Modenbeschreibung; die Eigenwerte 1, i, -1, -i fehlen.

## D075-C132 (D075)

Aussage: Unter der Koordinatenaktion (a,b,c,d)↦(b,c,d,a) gehen die Modenkoordinaten (a-c, b-d, a-b+c-d) in (b-d, -(a-c), -(a-b+c-d)) über.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.cyclic_relative_mode_action` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b c d : ℝ), (b - d, c - a, b - c + d - a) = (b - d, -(a - c), -(a - b + c - d))`
  - Begründung: (b-d, c-a, b-c+d-a) = (b-d, -(a-c), -(a-b+c-d)): exakt die behauptete Transformation, gleicher Inhalt und Stärke.

## D075-C133 (D075)

Aussage: Die Determinante der Zyklusaktion auf V ist -1, nach zwei Schritten +1; der einzelne Zyklus ist in dieser Darstellung keine orientierungserhaltende 3D-Rotation.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.cycle_reverses_volume` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (a b c d e f g h i : ℝ),
  CarmenCore.det3 (-a - d - g) (-b - e - h) (-c - f - i) a b c d e f = -CarmenCore.det3 a b c d e f g h i`
  - Begründung: Die Vorzeichenumkehr des det3-Volumens unter der Chart-Aktion des Zyklus ist formalisiert; der Wert −1 als Norm und der Zweischrittfall +1 fehlen.
- `CarmenCore.cycle_chart_det` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `CarmenCore.det3 (-1) (-1) (-1) 1 0 0 0 1 0 = -1`
  - Begründung: Ein konkreter Determinantenwert −1 für den Chart-Basisvektor - Beispiel, keine allgemeine Aussage.

## D075-C134 (D075)

Aussage: Zusatzinvarianz unter der zweiten Permutation B=(0 1 3 2) (aktive Koordinaten (c,a,d,b)) erzwingt p=q: der Testvektor (1,1,0,0) liefert vor und nach der Transformation 2+2p=2+2q.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.second_cycle_selects_equal_pairs` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (p q : ℝ), (∀ (a b c d : ℝ), CarmenCore.cyclicQ p q a b c d = CarmenCore.cyclicQ p q c a d b) → p = q`
  - Begründung: ∀-Invarianz unter (a,b,c,d)↦(c,a,d,b) ⟹ p=q: gleicher Inhalt, gleiche Stärke (Lean benutzt denselben Testvektor).

## D075-C135 (D075)

Aussage: Korollar: Mit der Zentrierung folgt p=q=-1/3 und die drei nichttrivialen Eigenwerte sind λ_1=λ_2=λ_3=4/3 - der reguläre Simplex ist selektiert.

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.equal_pairs_select_tetrahedron` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (p q : ℝ), 1 + 2 * p + q = 0 → p = q → p = -1 / 3 ∧ q = -1 / 3`
  - Begründung: 1+2p+q=0 und p=q ⟹ p=q=-1/3: der Selektionsteil, gleicher Inhalt und Stärke.
- `CarmenCore.two_cycle_equal_modes` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (p q : ℝ),
  1 + 2 * p + q = 0 →
    (∀ (a b c d : ℝ), CarmenCore.cyclicQ p q a b c d = CarmenCore.cyclicQ p q c a d b) →
      1 - q = 4 / 3 ∧ 1 - 2 * p + q = 4 / 3`
  - Begründung: 1-q=4/3 und 1-2p+q=4/3: die Modenkoeffizienten 4/3 im Zwei-Zyklen-Fall, gleicher Gehalt zur λ-Aussage.

## D075-C143 (D075)

Aussage: Aus v_g=Lf/N folgt v_g/f=L/N und mit E=hf die Identität E=h·v_g·N/L.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.traversal_energy` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (L f N h : ℝ), L ≠ 0 → N ≠ 0 → h * CarmenCore.traversal L f N * N / L = h * f`
  - Begründung: h·traversal L f N ·N/L = h·f für L,N≠0: die Identität in Umkehrrichtung, gleicher Inhalt und Stärke.
- `CarmenCore.traversal_per_cycle` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (L f N : ℝ), f ≠ 0 → N ≠ 0 → CarmenCore.traversal L f N * CarmenCore.period f = L / N`
  - Begründung: traversal·period = L/N: die im Manuskript mitgenannte Zwischenform v_g/f = L/N, gleicher Inhalt und Stärke.

## D075-C145 (D075)

Aussage: Wird N'=N_0·λ'/λ aus gemessenen Wellenlängen berechnet und f=c/λ eingesetzt, so wird f'=c/λ' lediglich zurückgewonnen - keine unabhängige Spektralvorhersage.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.wavelength_input_reproduces_c_over_lambda` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (N0 old new c : ℝ), N0 ≠ 0 → old ≠ 0 → new ≠ 0 → c / old * N0 / CarmenCore.countFromWavelength N0 old new = c / new`
  - Begründung: (c/old)·N0/countFromWavelength N0 old new = c/new: die Rückgewinnungsidentität, gleicher Inhalt und Stärke.

## D075-C146 (D075)

Aussage: Definitionen aus der RSG-Arbeit: dρ=s(r)dr, k_eff=ks(r) für festes k, und im koordinatenbezogenen Modell die Laufzeit t_12=c^{-1}∫_{r_1}^{r_2}s(r)dr.

Status DEFINITION, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.finite_path_time` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (n : ℕ) (s : ℕ → ℝ) (c : ℝ), ∑ j ∈ Finset.range n, s j / c = (∑ j ∈ Finset.range n, s j) / c`
  - Begründung: Die endliche Summenform Σ s_j/c = (Σ s_j)/c ist formalisiert - die diskrete Entsprechung; das Integralmodell t_12=c^{-1}∫s dr selbst ist nicht definiert.

## D075-C147 (D075)

Aussage: Behauptung (mathematischer Teil): Das Laufzeitintegral ist pfadadditiv.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.finite_path_time` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (n : ℕ) (s : ℕ → ℝ) (c : ℝ), ∑ j ∈ Finset.range n, s j / c = (∑ j ∈ Finset.range n, s j) / c`
  - Begründung: Die diskrete Additivität (Summe der Abschnitte = Gesamtsumme, dividiert durch c) ist formalisiert; die Integralform fehlt.

## D075-C150 (D075)

Aussage: Definition: Im metrischen Vergleichsmodell ist der optische Faktor s_opt=L_r/D.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.opticalFactor` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 47)`
  - Begründung: opticalFactor Lr D = Lr/D: dieselbe Definition.

## D075-C151 (D075)

Aussage: Zwei Kalibrierungszweige: s_opt=S und D=1/S erzwingen L_r=1; setzt man dagegen den physikalischen Längenfaktor gleich s_opt, folgt bei Nichtentartung (s≠0) D=1.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.rsg_inverse_rate_flat_radial_ruler` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (S D Lr : ℝ), S ≠ 0 → D ≠ 0 → D = 1 / S → S = CarmenCore.opticalFactor Lr D → Lr = 1`
  - Begründung: D=1/S und S=opticalFactor Lr D ⟹ Lr=1: der erste Zweig, gleicher Inhalt und Stärke.
- `CarmenCore.optical_and_ruler_not_both_same` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (s D : ℝ), s ≠ 0 → D ≠ 0 → CarmenCore.opticalFactor s D = s → D = 1`
  - Begründung: opticalFactor s D=s mit s≠0 ⟹ D=1: der zweite Zweig, gleicher Inhalt und Stärke.
- `CarmenCore.optical_to_ruler` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (s Lr D : ℝ), D ≠ 0 → s = CarmenCore.opticalFactor Lr D → Lr = s * D`
  - Begründung: Lr=s·D bei gegebener optischer Gleichung: der Umformungsschritt des zweiten Zweigs als eigener Lean-Satz.

## D075-C153 (D075)

Aussage: Eine skalare Segmentierungsdifferenz kann in einem spiegelsymmetrischen Modell keine eindeutige nichtnullige spiegelungsungerade Bewegungsrichtung liefern.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.odd_scalar_selection_zero` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (F : ℝ → ℝ) (x : ℝ), F x = -F x → F x = 0`
  - Begründung: Der Kernschritt „F x = -F x ⟹ F x = 0“ ist formalisiert; dermodellhafte Rest (Eindeutigkeit, Richtung) fehlt.

## D075-C155 (D075)

Aussage: Eine gewöhnliche differenzierbare Abbildung zweier unabhängiger Parameter hat lokal höchstens Rang zwei (das Differential ist eine lineare Abbildung mit zwei Argumenten).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.two_coordinate_det_zero` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (a b c d e f x y z u v w : ℝ),
  CarmenCore.det3 (a * x + b * u) (a * y + b * v) (a * z + b * w) (c * x + d * u) (c * y + d * v) (c * z + d * w)
      (e * x + f * u) (e * y + f * v) (e * z + f * w) =
    0`
  - Begründung: Die 3×3-Determinante einer Matrix aus zwei Koordinatenspalten verschwindet identisch: exakt der Rang-zwei-Gehalt, gleicher Inhalt und Stärke.

## D075-C158 (D075)

Aussage: Die dimensionslose Zahl N ersetzt nicht die Federkonstante K in der elastischen Energie K·N·s²/2 (die Energieskala bleibt unbestimmt).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.elastic_energy_scale` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (K N s a : ℝ), CarmenCore.elasticEnergy (a * K) N s = a * CarmenCore.elasticEnergy K N s`
  - Begründung: elasticEnergy (a·K) N s = a·elasticEnergy K N s: die K-Skalierung als Baustein.
- `CarmenCore.elastic_mass_calibration_free` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `CarmenCore.elasticEnergy 1 4 1 ≠ CarmenCore.elasticEnergy 2 4 1`
  - Begründung: elasticEnergy 1 4 1 ≠ elasticEnergy 2 4 1: ein Instanzbeispiel für die K-Abhängigkeit.

## D075-C159 (D075)

Aussage: Eine duale Skala c²/v erfüllt die Produktidentität v·(c²/v)=c² und ist für 0<v<c größer als c.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.dual_product` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (c v : ℝ), v ≠ 0 → v * CarmenCore.dualScale c v = c ^ 2`
  - Begründung: v·dualScale c v = c²: die Produktidentität, gleicher Inhalt und Stärke.
- `CarmenCore.dual_outside_light_scale` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (c v : ℝ), 0 < v → v < c → c < CarmenCore.dualScale c v`
  - Begründung: 0<v<v<c ⟹ c<dualScale c v: die Überlichtbehauptung, gleicher Inhalt und Stärke.

## D075-C168 (D075)

Aussage: Ein gemeinsamer positiver Redshift (Multiplikation aller Frequenzen mit D) ändert relative Modenverhältnisse und Reihenfolge nicht.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.common_redshift_ratio` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (D a b : ℝ), D ≠ 0 → b ≠ 0 → D * a / (D * b) = a / b`
  - Begründung: D·a/(D·b)=a/b bei D≠0, b≠0: die Verhältnisunveränderlichkeit, gleicher Inhalt.
- `CarmenCore.common_redshift_preserves_order` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (D a b : ℝ), 0 < D → (D * a < D * b ↔ a < b)`
  - Begründung: 0<D ⟹ (Da<Db ⟺ a<b): die Ordnungsunveränderlichkeit, gleicher Inhalt.

## D075-C179 (D075)

Aussage: Abstract-Behauptung: Die inverse Sagnac-Algebra trennt gerichtete Laufzeitdaten von einer unbekannten gemeinsamen Uhrenrate: die Richtungsinformation beta steckt allein im Verhältnis (tau_+-tau_-)/(tau_++tau_-), die gemeinsame Rate D wird zusätzlich über das Produkt mit bekannter Referenzzeit T_0 bestimmt (ausgearbeitet in §5.2).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.sagnac_detector_ratio` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (p m D : ℝ), D ≠ 0 → p + m ≠ 0 → (D * p - D * m) / (D * p + D * m) = (p - m) / (p + m)`
  - Begründung: D-Elimination im Verhältnis (D*p-D*m)/(D*p+D*m)=(p-m)/(p+m): die gerichteten Laufzeitdaten werden von D getrennt - gleicher Inhalt, gleiche Stärke.
- `CarmenCore.clock_pair_inverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ),
  T ≠ 0 →
    D ≠ 0 →
      1 - β ≠ 0 →
        1 + β ≠ 0 →
          2 * CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D /
              (T * (CarmenCore.clockPlus T β D + CarmenCore.clockMinus T β D)) =
            D`
  - Begründung: 2*tau_+*tau_-/(T_0*(tau_++tau_-))=D: die Rekonstruktion der unbekannten gemeinsamen Rate - gleicher Inhalt, gleiche Stärke.

## D076-C004 (D076)

Aussage: Für den Viertelzyklus j_n = n mod 4 und theta_n = n·pi/2 gilt: j_{n+4} = j_n, theta_{n+4} - theta_n = 2·pi, und der kleinste positive Rückkehrindex (kleinstes n > 0 mit j_n = 0) ist 4. Der nachfolgende Satz räumt ein, dass dies lediglich die Periodizität der gewählten Viertelphasen beweist; ein allgemeiner Zyklus der Länge m > 0 erfüllt ebenso (n+m) mod m = n mod m.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.phase_period` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (n : ℕ), CarmenCore.phase (n + 4) = CarmenCore.phase n`
  - Begründung: phase n = n % 4 gibt j_n exakt wieder; phase (n+4) = phase n ist dieselbe Identität.
- `CarmenCore.full_angle` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (n : ℕ), CarmenCore.angle (n + 4) - CarmenCore.angle n = 2 * Real.pi`
  - Begründung: angle n = n*(pi/2) ist die Manuskriptdefinition theta_n; angle (n+4) - angle n = 2*pi ist dieselbe Aussage.
- `CarmenCore.phase_first_return` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (n : ℕ), 0 < n → CarmenCore.phase n = 0 → 4 ≤ n`
  - Begründung: 0 < n → phase n = 0 → 4 ≤ n ist äquivalent zu „kleinster positiver Rückkehrindex ist vier“.
- `CarmenCore.arbitrary_cycle` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (m n : ℕ), (n + m) % m = n % m`
  - Begründung: (n+m) % m = n % m für alle m, n ist der generalisierende Zusatzsatz des Manuskripts.

## D076-C005 (D076)

Aussage: Ausschlusssatz: (a) Keine Funktion allein des Phasenlabels ist streng monoton als Zeitfunktion; Begründung F(j_0) = F(j_4) bei 0 < 4. (b) Selbst ein nichtperiodischer Ereignisindex bestimmt keine physikalische Dauer: mit positiven a ≠ b führen dieselben vier Übergänge zu den Dauern 4a und 4b; die absolute Zeitskala ist nicht durch den Zyklus bestimmt.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.phase_only_not_strict_clock` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (F : ℕ → ℝ), ¬StrictMono fun n => F (CarmenCore.phase n)`
  - Begründung: ¬ StrictMono (fun n => F (phase n)) für beliebiges F ist derselbe Ausschluss in gleicher Stärke.
- `CarmenCore.phase_not_injective` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `¬Function.Injective CarmenCore.phase`
  - Begründung: Nichtinjektivität von phase ist der Beweiskern (phase 0 = phase 4).
- `CarmenCore.four_phase_does_not_fix_duration` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (a b : ℝ), 0 < a → 0 < b → a ≠ b → 0 < 4 * a ∧ 0 < 4 * b ∧ 4 * a ≠ 4 * b`
  - Begründung: beweist 4a ≠ 4b bei a ≠ b und beide positiv; die interpretative Nicht-Bestimmtheit der Dauer ist mehr.

## D076-C006 (D076)

Aussage: Für phi = (1+sqrt(5))/2 > 1 gilt phi^2 = phi + 1.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.golden_sq` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `CarmenCore.golden ^ 2 = CarmenCore.golden + 1`
  - Begründung: golden = (1 + sqrt 5)/2 wie im Manuskript; golden^2 = golden + 1 ist dieselbe Identität.
- `CarmenCore.golden_gt_one` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `1 < CarmenCore.golden`
  - Begründung: 1 < golden entspricht phi > 1.

## D076-C007 (D076)

Aussage: Definition: Für R_0 > 0 ist R_n = R_0·phi^n; daraus ergeben sich die Rekursionsgleichungen R_{n+1} = phi·R_n, R_{n+2} = R_{n+1} + R_n (Fibonacci-Form) und R_{n+4} = phi^4·R_n = (3·phi+2)·R_n.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.growth.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (R : ℝ) (n : ℕ), CarmenCore.growth R n = R * CarmenCore.golden ^ n`
  - Begründung: growth R n = R * golden^n definiert dasselbe Objekt auf dieselbe Weise.
- `CarmenCore.growth_step` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (R : ℝ) (n : ℕ), CarmenCore.growth R (n + 1) = CarmenCore.golden * CarmenCore.growth R n`
  - Begründung: growth R (n+1) = golden * growth R n entspricht R_{n+1} = phi R_n.
- `CarmenCore.growth_fibonacci` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (R : ℝ) (n : ℕ), CarmenCore.growth R (n + 2) = CarmenCore.growth R (n + 1) + CarmenCore.growth R n`
  - Begründung: growth R (n+2) = growth R (n+1) + growth R n entspricht der Fibonacci-Form.
- `CarmenCore.growth_cycle` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (R : ℝ) (n : ℕ), CarmenCore.growth R (n + 4) = CarmenCore.golden ^ 4 * CarmenCore.growth R n`
  - Begründung: growth R (n+4) = golden^4 * growth R n entspricht R_{n+4} = phi^4 R_n; die Umformung phi^4 = 3 phi + 2 ist eine elementare Rechnung.

## D076-C008 (D076)

Aussage: Umkehrung: Gilt R_n = R_0·g^n mit g > 0 und R_0 ≠ 0 sowie R_2 = R_1 + R_0, dann folgt g^2 − g − 1 = 0; die einzige positive Wurzel ist g = phi. Die Fibonacci-Rekursion (nicht der Vierzyklus) selektiert den goldenen Schnitt.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.fibonacci_ratio_selects_golden` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (g : ℝ), 0 < g → ∀ (R : ℝ), R ≠ 0 → R * g ^ 2 = R * g + R → g = CarmenCore.golden`
  - Begründung: 0 < g, R ≠ 0, R*g^2 = R*g + R → g = golden ist dieselbe Selektionsaussage.
- `CarmenCore.golden_unique_positive` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (g : ℝ), 0 < g → g ^ 2 = g + 1 → g = CarmenCore.golden`
  - Begründung: Einzigkeit der positiven Wurzel von g^2 = g + 1 als eigener Satz.

## D076-C009 (D076)

Aussage: Definition der kontinuierlichen Darstellung: R(theta) = R_0·exp((2·theta/pi)·log phi), äquivalent log_phi(R(theta)/R_0) = 2·theta/pi.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.spiral.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (R θ : ℝ), CarmenCore.spiral R θ = R * Real.exp (2 * θ / Real.pi * Real.log CarmenCore.golden)`
  - Begründung: spiral R theta = R * exp ((2*theta/pi) * log golden) definiert dieselbe Funktion.
- `CarmenCore.spiral_log_index` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (R θ : ℝ), R ≠ 0 → Real.log (CarmenCore.spiral R θ / R) = 2 * θ / Real.pi * Real.log CarmenCore.golden`
  - Begründung: log (spiral R theta / R) = (2*theta/pi) * log golden ist die Logarithmusform.

## D076-C010 (D076)

Aussage: Die kontinuierliche Darstellung interpoliert die diskrete Skalierung und erfüllt R(theta + pi/2) = phi·R(theta) sowie R(theta + 2·pi) = phi^4·R(theta).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.spiral_quarter` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (R θ : ℝ), CarmenCore.spiral R (θ + Real.pi / 2) = CarmenCore.golden * CarmenCore.spiral R θ`
  - Begründung: spiral R (theta + pi/2) = golden * spiral R theta.
- `CarmenCore.spiral_full_turn` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (R θ : ℝ), CarmenCore.spiral R (θ + 2 * Real.pi) = CarmenCore.golden ^ 4 * CarmenCore.spiral R θ`
  - Begründung: spiral R (theta + 2*pi) = golden^4 * spiral R theta.
- `CarmenCore.spiral_discrete` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (R : ℝ) (n : ℕ), CarmenCore.spiral R (CarmenCore.angle n) = CarmenCore.growth R n`
  - Begründung: spiral R (angle n) = growth R n beweist die Interpolation der diskreten Skalierung.

## D076-C011 (D076)

Aussage: Der mathematische Wert pi ist nicht 2·phi; eine etwaige effektive Umfang-Radius-Relation wäre eine andere geometrische Observable.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.pi_lt_two_golden` – **STRONGER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `Real.pi < 2 * CarmenCore.golden`
  - Begründung: beweist die stärkere Aussage pi < 2*golden, daraus folgt pi ≠ 2*golden; die exakte Ungleichheit pi ≠ 2 phi selbst ist nicht als Satz vorhanden.

## D076-C013 (D076)

Aussage: Definition der abstrakten Phasenquadraturen-Operatoren: J = [[0,−1],[1,0]] und U = phi·J (Darstellung der zwei gewählten Grundgesetze; die Komponenten (x,y) sind keine vorausgesetzten Raumachsen).

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.quarter.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ), CarmenCore.quarter x = (-x.2, x.1)`
  - Begründung: quarter x = (−x.2, x.1) ist die Operation von J als Abbildung.
- `CarmenCore.goldQuarter.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ), CarmenCore.goldQuarter x = (-CarmenCore.golden * x.2, CarmenCore.golden * x.1)`
  - Begründung: goldQuarter x = (−golden*x.2, golden*x.1) ist die Operation von U = phi·J als Abbildung.

## D076-C014 (D076)

Aussage: Algebraische Konsequenzen: J^2 = −I, J^4 = I, U^n = phi^n·J^n; insbesondere U^4 = phi^4·I, det U = phi^2, U^T·U = phi^2·I; der Operator ist invertierbar.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.quarter_fourth` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ), CarmenCore.quarter (CarmenCore.quarter (CarmenCore.quarter (CarmenCore.quarter x))) = x`
  - Begründung: Vierfache Anwendung von quarter ergibt die Identität: J^4 = I.
- `CarmenCore.quarter_squared` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ), CarmenCore.quarter (CarmenCore.quarter x) = (-x.1, -x.2)`
  - Begründung: quarter (quarter x) = (−x.1, −x.2) ist J^2 = −I.
- `CarmenCore.gold_quarter_fourth` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ),
  CarmenCore.goldQuarter (CarmenCore.goldQuarter (CarmenCore.goldQuarter (CarmenCore.goldQuarter x))) =
    (CarmenCore.golden ^ 4 * x.1, CarmenCore.golden ^ 4 * x.2)`
  - Begründung: goldQuarter^4 x = (golden^4*x.1, golden^4*x.2) ist U^4 = phi^4 I.
- `CarmenCore.gold_quarter_norm` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ),
  (CarmenCore.goldQuarter x).1 ^ 2 + (CarmenCore.goldQuarter x).2 ^ 2 = CarmenCore.golden ^ 2 * (x.1 ^ 2 + x.2 ^ 2)`
  - Begründung: Normquadrate: ||goldQuarter x||^2 = golden^2 ||x||^2 für alle x ist äquivalent zu U^T U = phi^2 I.
- `CarmenCore.gold_quarter_det` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `CarmenCore.golden * CarmenCore.golden = CarmenCore.golden ^ 2`
  - Begründung: rein arithmetisches Fragment (golden^2 = golden*golden) ohne Determinanteninhalt

## D076-C016 (D076)

Aussage: Definition (als zu bestätigende Interpretation): vier positive dimensionslose Latenzen l_j mit N_eff = Summe l_j, S = N_eff/4, Xi = S − 1, D = 4/N_eff.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.latency.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `∀ (a b c d : ℝ), CarmenCore.latency a b c d = a + b + c + d`
  - Begründung: latency a b c d = a+b+c+d definiert die Latenzsumme N_eff auf dieselbe Weise.
- `CarmenCore.segmentFactor.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `∀ (N : ℝ), CarmenCore.segmentFactor N = N / 4`
  - Begründung: segmentFactor N = N/4 definiert S = N/4.
- `CarmenCore.xi.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `∀ (N : ℝ), CarmenCore.xi N = CarmenCore.segmentFactor N - 1`
  - Begründung: xi N = segmentFactor N − 1 definiert Xi = S − 1.
- `CarmenCore.clockRate.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `∀ (N : ℝ), CarmenCore.clockRate N = 4 / N`
  - Begründung: clockRate N = 4/N definiert D = 4/N.

## D076-C017 (D076)

Aussage: Operative Deutung: bei unabhängig kalibriertem t_0 > 0 pro Übergang hat der Referenzzyklus die Dauer 4·t_0 und der latenzgewichtete Zyklus t_0·N_eff; ihr Verhältnis ist D = 4/N_eff.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.operational_rate` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `∀ (t0 N : ℝ), t0 ≠ 0 → N ≠ 0 → 4 * t0 / (N * t0) = CarmenCore.clockRate N`
  - Begründung: (4*t0)/(N*t0) = clockRate N für t0 ≠ 0, N ≠ 0 ist genau das Verhältnis der beiden Zyklusdauern.
- `CarmenCore.duration_scale_invariant` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `∀ (T U k : ℝ), U ≠ 0 → k ≠ 0 → k * T / (k * U) = T / U`
  - Begründung: Skalierungsinvarianz von k*T/(k*U) ist ein Hilfsschritt dieser Deutung.

## D076-C018 (D076)

Aussage: Die Definition erlaubt reelle (nicht ganzzahlige) effektive Segmentzahlen und erhält die vier Phasenlabels; sie ist nicht aus deren Existenz abgeleitet. Aus einer einzigen Summe (N_eff) lassen sich die vier Latenzen nicht eindeutig rekonstruieren.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.same_latency_different_phases` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `CarmenCore.latency 1 1 1 1 = CarmenCore.latency (1 / 2) (3 / 2) 1 1 ∧ 1 ≠ 1 / 2`
  - Begründung: beweist ein konkretes Beispiel (latency 1 1 1 1 = latency 1/2 3/2 1 1 ∧ 1 ≠ 1/2) statt der allgemeinen Nicht-Eindeutigkeit.
- `CarmenCore.noninteger_effective_count` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `CarmenCore.latency 1 1 1 (1 / 2) = 7 / 2`
  - Begründung: Instanzbeispiel latency 1 1 1 (1/2) = 7/2 für reelle Segmentzahlen.

## D076-C019 (D076)

Aussage: Bedingte Definition mit Referenzfrequenz f_0 > 0: f_struct = f_0·S, f_clock = f_0/S; daraus die Identität f_struct·f_clock = f_0^2.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.structuralFrequency` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 59)`
  - Begründung: structuralFrequency f0 N = f0*N/4 definiert f_struct = f_0·S auf dieselbe Weise.
- `CarmenCore.coordinateClockFrequency` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 60)`
  - Begründung: coordinateClockFrequency f0 N = f0*clockRate N definiert f_clock = f_0/S.
- `CarmenCore.structural_clock_product` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `∀ (f0 N : ℝ), N ≠ 0 → CarmenCore.structuralFrequency f0 N * CarmenCore.coordinateClockFrequency f0 N = f0 ^ 2`
  - Begründung: struktur-·Uhren-Frequenz = f0^2 für N ≠ 0 ist die mitgelieferte Produktidentität.

## D076-C020 (D076)

Aussage: Würden f_struct = f_0·S und f_clock = f_0/S dieselbe physikalische Frequenz bezeichnen, ergäbe sich S^2 = 1 und wegen S > 0 zwingend N = 4. Die ältere Beziehung f = N/4 und die spätere Uhrenkonvention D = 4/N können nur als verschiedene normierte Größen nebeneinander bestehen.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.same_frequency_forces_reference` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `∀ (f0 N : ℝ), 0 < f0 → 0 < N → CarmenCore.structuralFrequency f0 N = CarmenCore.coordinateClockFrequency f0 N → N = 4`
  - Begründung: structuralFrequency = coordinateClockFrequency → N = 4 ist derselbe Zwang in gleicher Stärke.
- `CarmenCore.inverse_ratios_conflict` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (N M : ℝ), 0 < N → 0 < M → N / M = M / N → N = M`
  - Begründung: Hilfsresultat N/M = M/N → N = M für die Reziprozitätsdiskussion.

## D076-C021 (D076)

Aussage: E = hf und E = hf·S sind bei hf ≠ 0 nur dann identisch, wenn S = 1 (entsprechend N = 4).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.energy_convention_conflict` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Clock`)
  - Typ: `∀ (h f N : ℝ), h ≠ 0 → f ≠ 0 → h * f * (N / 4) = h * f → N = 4`
  - Begründung: h*f*(N/4) = h*f → N = 4 bei h ≠ 0, f ≠ 0; zusammen mit segmentFactor 4 = 1 genau die Manuskriptaussage (S = 1 ⟺ N = 4).

## D076-C022 (D076)

Aussage: Unter der angenommenen Uhrenrelation dτ = D dt gilt für ein stationäres Signal mit Koordinatenfrequenz f: ν = f/D; zwei stationäre Orte e, o liefern ν_o/ν_e = D_e/D_o = N_o/N_e und f_clock,o/f_clock,e = D_o/D_e = N_e/N_o. Die Quotienten sind reziprok, aber unterschiedliche Messvorgänge.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.clock_frequency_ratio` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (f N M : ℝ),
  f ≠ 0 → N ≠ 0 → M ≠ 0 → CarmenCore.coordinateClockFrequency f M / CarmenCore.coordinateClockFrequency f N = N / M`
  - Begründung: coordinateClockFrequency f M / coordinateClockFrequency f N = N/M ist die zweite Quotientenform.
- `CarmenCore.stationary_signal_ratio` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (f N M : ℝ), f ≠ 0 → N ≠ 0 → M ≠ 0 → CarmenCore.localSignalFrequency f M / CarmenCore.localSignalFrequency f N = M / N`
  - Begründung: localSignalFrequency f M / localSignalFrequency f N = M/N ist die erste Quotientenform (ν_o/ν_e).

## D076-C024 (D076)

Aussage: Bedingter No-Go-Test: Wenn ein Retuning die Koordinatenfrequenz gerade so ändert, dass f_coord = f_0·D gilt, wird ν = f_0 konstant; ein solches vollständiges Nachstimmen würde jede auf dieser Vergleichsdefinition beruhende Rotverschiebung auslöschen. Es ist ein enger Ausschlusssatz, kein Beweis eines universellen Photonentransportgesetzes aus Phase.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.locked_signal_no_shift` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (f D1 D2 : ℝ), D1 ≠ 0 → D2 ≠ 0 → f * D1 / D1 = f * D2 / D2`
  - Begründung: (f*D1)/D1 = (f*D2)/D2 für alle D1 ≠ 0, D2 ≠ 0 besagt exakt: bei f_coord = f_0·D ist die gemessene Frequenz ν = f_0 ortsunabhängig.

## D076-C025 (D076)

Aussage: Für drei positive Frequenzwerte a, b, c gilt exakt log(a/b) + log(b/c) + log(c/a) = 0.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.endpoint_log_triangle` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (a b c : ℝ), 0 < a → 0 < b → 0 < c → Real.log (a / b) + Real.log (b / c) + Real.log (c / a) = 0`
  - Begründung: Real.log (a/b) + Real.log (b/c) + Real.log (c/a) = 0 für a, b, c > 0 ist dieselbe Identität.
- `CarmenCore.endpoint_triangle` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (a b c : ℝ), a ≠ 0 → b ≠ 0 → c ≠ 0 → a / b * (b / c) * (c / a) = 1`
  - Begründung: produktformiges Pendant (a/b)(b/c)(c/a) = 1 als Hilfsresultat.

## D076-C027 (D076)

Aussage: Sind d(i,j) gerichtete Vergleichsdaten auf einem vollständigen Graphen und sind alle gerichteten Dreieckssummen null (einschließlich wiederholter Knoten), dann folgt d(i,i) = 0, d(i,j) = −d(j,i), und mit Anker o gilt d(i,j) = p(i) − p(j) mit p(i) = d(i,o).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.closed_edges_exact` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ {ι : Type} (o : ι) (d : ι → ι → ℝ), CarmenCore.triangleClosed d → CarmenCore.exactEdges d`
  - Begründung: triangleClosed d (∀ i j k, d i j + d j k + d k i = 0) → exactEdges d (∃ p, d i j = p i − p j) ist derselbe Satz; der Beweis liefert die Konstruktion p i = d i o.
- `CarmenCore.triangleClosed` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 59)`
  - Begründung: Definition der Dreieckschließung einschließlich wiederholter Knoten (universell über i, j, k).

## D076-C028 (D076)

Aussage: Umgekehrt: Für eine Potentialform d(i,j) = p(i) − p(j) teleskopieren alle Dreieckssummen (sind null).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.exact_edges_closed` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ {ι : Type} (d : ι → ι → ℝ), CarmenCore.exactEdges d → CarmenCore.triangleClosed d`
  - Begründung: exactEdges d → triangleClosed d ist genau die Teleskopier-Aussage.

## D076-C029 (D076)

Aussage: Die Eichtransformation d(i,j) ↦ d(i,j) + u(i) − u(j) ändert keine Schleifensumme (Dreieckssumme).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.triangle_gauge_invariant` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (ab bc ca pa pb pc : ℝ), ab + pa - pb + (bc + pb - pc) + (ca + pc - pa) = ab + bc + ca`
  - Begründung: (ab+pa−pb)+(bc+pb−pc)+(ca+pc−pa) = ab+bc+ca ist exakt die Invarianz der Dreieckssumme unter d ↦ d + u(i) − u(j).

## D076-C030 (D076)

Aussage: Ein Nichtnullresiduum zeigt Nichtintegrabilität der spezifizierten Vergleichsdaten; ohne physikalisches Transportgesetz folgt daraus kein bestimmter Riemann-Tensor.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.edge_residual_obstruction` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ {ι : Type} (d : ι → ι → ℝ) (i j k : ι), d i j + d j k + d k i ≠ 0 → ¬CarmenCore.exactEdges d`
  - Begründung: deckt den ersten Teilsatz: d i j + d j k + d k i ≠ 0 → ¬ exactEdges d.

## D076-C031 (D076)

Aussage: Definition (Produktmodell): D(x,y) = 1/(S_in(x)·S_out(y)) mit innerem Faktor S_in und äußerem Faktor S_out.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.totalRate.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Factorization`)
  - Typ: `∀ (i o : ℝ), CarmenCore.totalRate i o = 1 / (i * o)`
  - Begründung: totalRate i o = 1/(i*o) definiert dieselbe Produktform auf dieselbe Weise.

## D076-C032 (D076)

Aussage: Eine einzelne Rate kann die beiden Faktoren nicht trennen: die Transformation (S_in, S_out) ↦ (k·S_in, S_out/k) mit k > 0 lässt D(x,y) = 1/(S_in·S_out) unverändert.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.total_rate_degeneracy` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Factorization`)
  - Typ: `∀ (i o k : ℝ), i ≠ 0 → o ≠ 0 → k ≠ 0 → CarmenCore.totalRate (k * i) (o / k) = CarmenCore.totalRate i o`
  - Begründung: totalRate (k*i) (o/k) = totalRate i o für alle k ≠ 0 ist genau die Skalierungsentartung.
- `CarmenCore.factors_not_identified` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Factorization`)
  - Typ: `CarmenCore.totalRate 1 2 = CarmenCore.totalRate 2 1 ∧ 1 ≠ 2`
  - Begründung: Instanzbeispiel totalRate 1 2 = totalRate 2 1.

## D076-C033 (D076)

Aussage: Rechteckkriterium: Für positive D(x,y) ist die Bedingung D(x,y)·D(x_0,y_0) = D(x,y_0)·D(x_0,y) für alle x,y notwendig und hinreichend für Rang-eins-Separabilität D(x,y) = a(x)·b(y). Hinrichtung: Multiplikation der Faktoren. Rückrichtung: Konstruktion a(x) = D(x,y_0), b(y) = D(x_0,y)/D(x_0,y_0); ein normierter Referenzwert beseitigt die verbleibende Skalierungsfreiheit.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.rectangle_factorization` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Factorization`)
  - Typ: `∀ {ι κ : Type} (i0 : ι) (j0 : κ) (D : ι → κ → ℝ),
  D i0 j0 ≠ 0 → (∀ (i : ι) (j : κ), D i j * D i0 j0 = D i j0 * D i0 j) → ∃ a b, ∀ (i : ι) (j : κ), D i j = a i * b j`
  - Begründung: D i j * D i0 j0 = D i j0 * D i0 j (∀ i j) und D i0 j0 ≠ 0 → ∃ a b, D i j = a i * b j; die Lean-Konstruktion nutzt genau die Manuskript-Definitionen von a und b.
- `CarmenCore.factorization_rectangle` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Factorization`)
  - Typ: `∀ {ι κ : Type} (D : ι → κ → ℝ),
  (∃ a b, ∀ (i : ι) (j : κ), D i j = a i * b j) → ∀ (i k : ι) (j l : κ), D i j * D k l = D i l * D k j`
  - Begründung: Notwendigkeit: Faktorisierung → D i j * D k l = D i l * D k j (Rechteckbedingung).
- `CarmenCore.factorization_unique_normalized` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Factorization`)
  - Typ: `∀ {ι κ : Type} (i0 : ι) (a a' : ι → ℝ) (b b' : κ → ℝ) (j0 : κ),
  a i0 = 1 → a' i0 = 1 → b j0 ≠ 0 → (∀ (i : ι) (j : κ), a i * b j = a' i * b' j) → a = a' ∧ b = b'`
  - Begründung: Eindeutigkeit der Zerlegung bei normiertem Referenzwert (a i0 = 1, b j0 ≠ 0).
- `CarmenCore.rank_one_rectangle` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Factorization`)
  - Typ: `∀ (a b c d : ℝ), a * c * (b * d) = a * d * (b * c)`
  - Begründung: algebraischer Kern der Hinrichtung in Rang-eins-Form.

## D076-C034 (D076)

Aussage: Definition im idealisierten Führungsmodell (fester Laborumfang L, Referenzgeschwindigkeit c, konstantes beta = v/c mit |beta| < 1): T_0 = L/c, T_+ = T_0/(1−beta), T_− = T_0/(1+beta).

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.plusTime.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T b : ℝ), CarmenCore.plusTime T b = T / (1 - b)`
  - Begründung: plusTime T b = T/(1−b) definiert T_+ auf dieselbe Weise.
- `CarmenCore.minusTime.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T b : ℝ), CarmenCore.minusTime T b = T / (1 + b)`
  - Begründung: minusTime T b = T/(1+b) definiert T_− auf dieselbe Weise.

## D076-C035 (D076)

Aussage: Vier Identitäten der geraden und ungeraden Anteile der Laufzeiten: (T_+ + T_−)/(2T_0) = 1/(1−beta^2); (T_+ − T_−)/(2T_0) = beta/(1−beta^2); (T_+ − T_−)/(T_+ + T_−) = beta; geometrisches Mittel sqrt(T_+·T_−)/T_0 = 1/sqrt(1−beta^2).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.sagnac_sum` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (T b : ℝ), 1 - b ≠ 0 → 1 + b ≠ 0 → CarmenCore.plusTime T b + CarmenCore.minusTime T b = 2 * T / (1 - b ^ 2)`
  - Begründung: plusTime + minusTime = 2*T/(1−b^2) ist die Summenidentität.
- `CarmenCore.sagnac_difference` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (T b : ℝ), 1 - b ≠ 0 → 1 + b ≠ 0 → CarmenCore.plusTime T b - CarmenCore.minusTime T b = 2 * T * b / (1 - b ^ 2)`
  - Begründung: plusTime − minusTime = 2*T*b/(1−b^2) ist die Differenzidentität.
- `CarmenCore.sagnac_normalized` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (T b : ℝ),
  T ≠ 0 →
    1 - b ≠ 0 →
      1 + b ≠ 0 →
        (CarmenCore.plusTime T b - CarmenCore.minusTime T b) / (CarmenCore.plusTime T b + CarmenCore.minusTime T b) = b`
  - Begründung: (plusTime − minusTime)/(plusTime + minusTime) = b ist die Quotientenidentität.
- `CarmenCore.clock_pair_product` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ),
  1 - β ≠ 0 → 1 + β ≠ 0 → CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D = D ^ 2 * T ^ 2 / (1 - β ^ 2)`
  - Begründung: liefert mit D = 1 das Produkt T_+·T_− = T_0^2/(1−b^2), woraus das geometrische Mittel durch Wurzelziehen folgt; die Wurzelidentität selbst ist kein Lean-Satz.
- `CarmenCore.sagnac_proper_sum` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (T β : ℝ),
  |β| < 1 → (CarmenCore.plusTime T β + CarmenCore.minusTime T β) * √(1 - β ^ 2) = 2 * T * CarmenCore.lorentz β`
  - Begründung: verwandte Lorentz-normierte Summenformel.

## D076-C036 (D076)

Aussage: Die geometrische Reihe besitzt den exakten Rest beta^n/(1−beta) nach den ersten n Termen; für |beta| < 1 verschwindet er (im Grenzwert). Die Korrekturterme sind Reihenterme, nicht getrennte physikalische Photonenbewegungen.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.geometric_remainder` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (b : ℝ) (n : ℕ), (1 - b) * ∑ j ∈ Finset.range n, b ^ j = 1 - b ^ n`
  - Begründung: (1−b)·sum b^j = 1−b^n ist der exakte Rest in umgestellter Form.
- `CarmenCore.geometric_series_limit_error` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (T b : ℝ) (n : ℕ), 1 - b ≠ 0 → T / (1 - b) - T * ∑ j ∈ Finset.range n, b ^ j = T * b ^ n / (1 - b)`
  - Begründung: T/(1−b) − T·sum_{j<n} b^j = T*b^n/(1−b) ist die exakte Restformel.
- `CarmenCore.geometric_remainder_tends_zero` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.SpiralRelativity`)
  - Typ: `∀ (T β : ℝ), |β| < 1 → Filter.Tendsto (fun n => T / (1 - β) - T * ∑ j ∈ Finset.range n, β ^ j) Filter.atTop (nhds 0)`
  - Begründung: Konvergenz des Rests gegen null für |beta| < 1.

## D076-C037 (D076)

Aussage: Für L = 2·pi·R und v = omega·R beträgt die Koordinatenzeitdifferenz T_+ − T_− = 4·pi·R^2·omega/(c^2 − omega^2·R^2).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.circle_area_relation` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (R w c : ℝ),
  c ^ 2 - (w * R) ^ 2 ≠ 0 →
    2 * (2 * Real.pi * R) * (w * R) / (c ^ 2 - (w * R) ^ 2) = 4 * (Real.pi * R ^ 2) * w / (c ^ 2 - (w * R) ^ 2)`
  - Begründung: algebraischer Kern der Umstellung; Differenzformel und Einsetzungen fehlen im Satz

## D076-C038 (D076)

Aussage: Zahlentabelle der Koeffizienten der Reihen von (1−beta^2)^{−1} (alle geraden Koeffizienten 1) und von (1−beta^2)^{−1/2} (Koeffizienten 1, 1/2, 3/8, 5/16, 35/128 für Potenzen beta^0, beta^2, beta^4, beta^6, beta^8).

Status NUMERICAL_ONLY, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.geometric_remainder` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (b : ℝ) (n : ℕ), (1 - b) * ∑ j ∈ Finset.range n, b ^ j = 1 - b ^ n`
  - Begründung: deckt die erste Tabellenzeile (geometrische Reihe); die binomische Reihe (1−b^2)^{−1/2} ist nicht formalisiert.

## D076-C040 (D076)

Aussage: Inverse Rekonstruktion ohne vorausgesetzte Lorentz-Uhr: Sei D > 0 unbekannt und während beider Läufe konstant, tau_± = D·T_±. Dann gilt beta = (tau_+ − tau_−)/(tau_+ + tau_−) und D = 2·tau_+·tau_−/(T_0·(tau_+ + tau_−)). Beweis: Quotient eliminiert D; tau_+·tau_− = D^2·T_0^2/(1−beta^2); Summe = 2·D·T_0/(1−beta^2); Division ergibt die zweite Formel.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.clock_pair_inverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ),
  T ≠ 0 →
    D ≠ 0 →
      1 - β ≠ 0 →
        1 + β ≠ 0 →
          2 * CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D /
              (T * (CarmenCore.clockPlus T β D + CarmenCore.clockMinus T β D)) =
            D`
  - Begründung: 2*clockPlus*clockMinus/(T*(clockPlus+clockMinus)) = D ist genau die zweite Formel (tau_± = clockPlus/minus).
- `CarmenCore.sagnac_detector_ratio` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (p m D : ℝ), D ≠ 0 → p + m ≠ 0 → (D * p - D * m) / (D * p + D * m) = (p - m) / (p + m)`
  - Begründung: (D*p−D*m)/(D*p+D*m) = (p−m)/(p+m) ist der D-Eliminationsschritt der beta-Formel.
- `CarmenCore.clock_pair_product` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ),
  1 - β ≠ 0 → 1 + β ≠ 0 → CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D = D ^ 2 * T ^ 2 / (1 - β ^ 2)`
  - Begründung: Produktformel clockPlus*clockMinus = D^2*T^2/(1−b^2) ist der Zwischenschritt des Beweises.
- `CarmenCore.sagnac_normalized` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (T b : ℝ),
  T ≠ 0 →
    1 - b ≠ 0 →
      1 + b ≠ 0 →
        (CarmenCore.plusTime T b - CarmenCore.minusTime T b) / (CarmenCore.plusTime T b + CarmenCore.minusTime T b) = b`
  - Begründung: die normierte Differenz ist beta.

## D076-C041 (D076)

Aussage: Für zwei positive Messzeiten und bekanntes T_0 > 0 ist |beta| < 1 automatisch; Einsetzen der rekonstruierten Werte reproduziert beide Zeiten. Ohne unabhängige Referenzzeit sind nur beta und das Produkt D·T_0 bestimmt.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_reconstruct_common_scale` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (p m : ℝ),
  0 < p → 0 < m → 2 * p * m / (p + m) / (1 - (p - m) / (p + m)) = p ∧ 2 * p * m / (p + m) / (1 + (p - m) / (p + m)) = m`
  - Begründung: beweist die Reproduktion von p und m aus beta = (p−m)/(p+m) und h = 2pm/(p+m); die Nicht-Identifizierbarkeit von D ohne T_0 ist nicht als eigener Satz formalisiert.
- `CarmenCore.chart_measured_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (p m : ℝ), 0 < p → 0 < m → CarmenCore.chartInverse (p / m) = (p - m) / (p + m)`
  - Begründung: chartInverse (p/m) = (p−m)/(p+m) für positive p, m (beta-Rekonstruktion).

## D076-C042 (D076)

Aussage: Nulltest-Größe P := tau_+·tau_−/T_0^2. Dann gilt P = D^2/(1−beta^2) und P = 1 genau dann, wenn D^2 = 1−beta^2; für D > 0 wählt dies eindeutig die relativistische Uhrenrate D = sqrt(1−beta^2).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.clock_pair_product` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ),
  1 - β ≠ 0 → 1 + β ≠ 0 → CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D = D ^ 2 * T ^ 2 / (1 - β ^ 2)`
  - Begründung: clockPlus*clockMinus = D^2*T^2/(1−b^2) ist P = D^2/(1−b^2) in umgestellter Form.
- `CarmenCore.clock_pair_nulltest_iff` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ), T ≠ 0 → |β| < 1 → (CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D = T ^ 2 ↔ D ^ 2 = 1 - β ^ 2)`
  - Begründung: clockPlus*clockMinus = T^2 ↔ D^2 = 1−b^2 ist die Äquivalenz des Nulltests.
- `CarmenCore.positive_reversible_rate` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ),
  0 < D → (∀ (x : ℝ × ℝ), CarmenCore.relativeTransfer β D (CarmenCore.relativeTransfer (-β) D x) = x) → D = √(1 - β ^ 2)`
  - Begründung: D > 0 und Reversibilität zwingt D = sqrt(1−b^2); hier wird die Eindeutigkeit aus dem Nulltest gefolgert, nicht aus der Reversibilität.

## D076-C043 (D076)

Aussage: Gegenmodell: Ein klassisches Signal mit derselben kinematischen Schließbedingung, aber D = 1 und beta = 3/5, besitzt P = 25/16 (nicht 1). Die Laufzeitasymmetrie ist gleich, die Uhrenphysik nicht; eine Verletzung des Nulltests wäre Anlass zur Prüfung der Annahmen, nicht automatisch ein SSZ-Nachweis.

Status NUMERICAL_ONLY, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.nonrelativistic_clock_counterexample` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `CarmenCore.clockPlus 1 (3 / 5) 1 * CarmenCore.clockMinus 1 (3 / 5) 1 ≠ 1`
  - Begründung: beweist clockPlus 1 (3/5) 1 * clockMinus 1 (3/5) 1 ≠ 1, also P ≠ 1 für das konkrete Gegenmodell, aber nicht den Wert 25/16.

## D076-C044 (D076)

Aussage: Definition: lineare Abbildung zweier Phasenquadraturen mit symmetrischer Matrix und gleichen Diagonalelementen, bei nichtverschwindendem Diagonalkoeffizienten notiert als M_beta(D) = (1/D)·[[1, beta],[beta, 1]] mit D > 0; beta ist zunächst nur ein Verhältnis von Koeffizienten.

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.relativeTransfer.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ) (x : ℝ × ℝ), CarmenCore.relativeTransfer β D x = ((x.1 + β * x.2) / D, (β * x.1 + x.2) / D)`
  - Begründung: relativeTransfer beta D x = ((x.1 + beta*x.2)/D, (beta*x.1 + x.2)/D) ist die Matrixaktion von M_beta(D) auf x.

## D076-C046 (D076)

Aussage: Mit dem zuvor definierten J gilt durch Matrixrechnung: J·M_beta(D)·J^{−1} = M_{−beta}(D) und M_beta(D)·M_{−beta}(D) = ((1−beta^2)/D^2)·I.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.quarter_reverses_transfer` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ) (x : ℝ × ℝ),
  CarmenCore.quarter (CarmenCore.relativeTransfer β D x) = CarmenCore.relativeTransfer (-β) D (CarmenCore.quarter x)`
  - Begründung: quarter (relativeTransfer beta D x) = relativeTransfer (−beta) D (quarter x) ist die J-Konjugation in Aktion.
- `CarmenCore.transfer_reverse_product` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ),
  D ≠ 0 →
    ∀ (x : ℝ × ℝ),
      CarmenCore.relativeTransfer β D (CarmenCore.relativeTransfer (-β) D x) =
        ((1 - β ^ 2) / D ^ 2 * x.1, (1 - β ^ 2) / D ^ 2 * x.2)`
  - Begründung: relativeTransfer beta D (relativeTransfer (−beta) D x) = ((1−b^2)/D^2)*x ist die Produktidentität.

## D076-C047 (D076)

Aussage: Bedingter Selektionssatz: Wenn die umgekehrte relative Transformation die ursprüngliche exakt aufhebt (M_beta·M_{−beta} = I für alle x), gilt genau dann D^2 = 1−beta^2; mit D > 0 folgt D = sqrt(1−beta^2) und damit |beta| < 1.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.transfer_reversibility_iff` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ),
  D ≠ 0 →
    ((∀ (x : ℝ × ℝ), CarmenCore.relativeTransfer β D (CarmenCore.relativeTransfer (-β) D x) = x) ↔ D ^ 2 = 1 - β ^ 2)`
  - Begründung: (∀ x, relativeTransfer beta D (relativeTransfer (−beta) D x) = x) ↔ D^2 = 1−beta^2 ist derselbe Selektionssatz in gleicher Stärke.
- `CarmenCore.positive_reversible_rate` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ),
  0 < D → (∀ (x : ℝ × ℝ), CarmenCore.relativeTransfer β D (CarmenCore.relativeTransfer (-β) D x) = x) → D = √(1 - β ^ 2)`
  - Begründung: 0 < D und Reversibilität → D = sqrt(1−b^2) ist die Folgerung.

## D076-C048 (D076)

Aussage: Setzt man N_in = 4/D, erhält man die Kerninvariante N_in^2·(1−beta^2) = 16 (unter D^2 = 1−beta^2).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.reversible_segment_invariant` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ), D ≠ 0 → D ^ 2 = 1 - β ^ 2 → (4 / D) ^ 2 * (1 - β ^ 2) = 16`
  - Begründung: (4/D)^2*(1−b^2) = 16 unter D^2 = 1−b^2 ist dieselbe Invariante.

## D076-C049 (D076)

Aussage: Die gerichteten Eigenmoden x+y und x−y haben Faktoren (1+beta)/D und (1−beta)/D; ihr Produkt ist genau (1−beta^2)/D^2; die Reversibilitätsforderung ist äquivalent zur Reziprozität dieser Faktoren (Produkt = 1).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.transfer_null_coordinates` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ) (x : ℝ × ℝ),
  (CarmenCore.relativeTransfer β D x).1 + (CarmenCore.relativeTransfer β D x).2 = (1 + β) / D * (x.1 + x.2) ∧
    (CarmenCore.relativeTransfer β D x).1 - (CarmenCore.relativeTransfer β D x).2 = (1 - β) / D * (x.1 - x.2)`
  - Begründung: Lichtkegelzerlegung: Koordinate x.1+x.2 wird mit (1+beta)/D skaliert, x.1−x.2 mit (1−beta)/D.
- `CarmenCore.directed_product_identity` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ), D ≠ 0 → (1 - β) / D * ((1 + β) / D) = (1 - β ^ 2) / D ^ 2`
  - Begründung: ((1−b)/D)*((1+b)/D) = (1−b^2)/D^2 ist die Produktidentität.
- `CarmenCore.directed_reciprocity_iff` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ), D ≠ 0 → ((1 - β) / D * ((1 + β) / D) = 1 ↔ D ^ 2 = 1 - β ^ 2)`
  - Begründung: deckt die Reziprozitätsseite; die Verknüpfung mit der Reversibilität erfolgt über transfer_reversibility_iff (C047)

## D076-C051 (D076)

Aussage: Kompositionsgesetz: Für zwei Parameter a, b und positive Raten D, E mit |a|, |b| < 1 gilt M_a(D)·M_b(E) = M_{(a+b)/(1+ab)}(D·E/(1+ab)).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.relative_composition` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b D E : ℝ),
  D ≠ 0 →
    E ≠ 0 →
      1 + a * b ≠ 0 →
        ∀ (x : ℝ × ℝ),
          CarmenCore.relativeTransfer a D (CarmenCore.relativeTransfer b E x) =
            CarmenCore.relativeTransfer ((a + b) / (1 + a * b)) (D * E / (1 + a * b)) x`
  - Begründung: relativeTransfer a D (relativeTransfer b E x) = relativeTransfer ((a+b)/(1+ab)) (D*E/(1+ab)) x für D, E ≠ 0, 1+a*b ≠ 0.
- `CarmenCore.transfer_composition_polynomial` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b x y : ℝ),
  x + b * y + a * (b * x + y) = (1 + a * b) * x + (a + b) * y ∧
    a * (x + b * y) + (b * x + y) = (a + b) * x + (1 + a * b) * y`
  - Begründung: die polynomialen Zähleridentitäten sind die Beweisglieder.

## D076-C052 (D076)

Aussage: Die Identität 1 − ((a+b)/(1+ab))^2 = ((1−a^2)(1−b^2))/(1+ab)^2 zeigt, dass die positive reversible Familie abgeschlossen bleibt.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.composition_radicand` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b : ℝ), 1 + a * b ≠ 0 → 1 - ((a + b) / (1 + a * b)) ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) / (1 + a * b) ^ 2`
  - Begründung: 1−((a+b)/(1+a*b))^2 = (1−a^2)*(1−b^2)/(1+a*b)^2 für 1+a*b ≠ 0 ist dieselbe Identität.

## D076-C053 (D076)

Aussage: Mit eta = artanh(beta) gilt die Darstellung M_beta = [[cosh eta, sinh eta],[sinh eta, cosh eta]] und die Additivität der Rapidität eta_12 = eta_1 + eta_2 (bekannte Algebra der kollinearen Lorentz-Boosts, als konditionales Resultat des Transferansatzes verstanden).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_eta_exp_ratio` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → Real.exp (2 * CarmenCore.chartEta b) = CarmenCore.chartRatio b`
  - Begründung: exp(2*chartEta b) = chartRatio b beweist die exponentielle Form der Rapiditätskarte; die cosh/sinh-Matrixdarstellung von M_beta selbst ist kein Lean-Satz.
- `CarmenCore.chart_ratio_composition` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (a b : ℝ),
  |a| < 1 →
    |b| < 1 →
      1 + a * b ≠ 0 →
        1 - (a + b) / (1 + a * b) ≠ 0 →
          CarmenCore.chartRatio ((a + b) / (1 + a * b)) = CarmenCore.chartRatio a * CarmenCore.chartRatio b`
  - Begründung: chartRatio((a+b)/(1+a*b)) = chartRatio a * chartRatio b entspricht eta_12 = eta_1 + eta_2 in der R-Karte.
- `CarmenCore.chart_eta_derivative` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → HasDerivAt CarmenCore.chartEta (CarmenCore.chartEven b) b`
  - Begründung: chartEta hat Ableitung chartEven = 1/(1−b^2) = G.

## D076-C054 (D076)

Aussage: Unter der reversiblen Normierung bewahrt M_beta die indefinite Form Q_L(x,y) = x^2 − y^2: M_beta^T·diag(1,−1)·M_beta = diag(1,−1). Der Vierteldrehungsoperator kehrt deren Vorzeichen um: Q_L(Jx) = −Q_L(x).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.transfer_preserves_difference` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (β D : ℝ),
  D ≠ 0 →
    D ^ 2 = 1 - β ^ 2 →
      ∀ (x : ℝ × ℝ), CarmenCore.phaseMetric (CarmenCore.relativeTransfer β D x) = CarmenCore.phaseMetric x`
  - Begründung: phaseMetric (relativeTransfer beta D x) = phaseMetric x unter D^2 = 1−b^2 ist die Invarianz von Q_L.
- `CarmenCore.chart_pair_invariant` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b D : ℝ),
  D ≠ 0 →
    D ^ 2 = 1 - b ^ 2 →
      ∀ (u v : ℝ × ℝ),
        CarmenCore.chartMinkowski (CarmenCore.relativeTransfer b D u) (CarmenCore.relativeTransfer b D v) =
          CarmenCore.chartMinkowski u v`
  - Begründung: Bilinearform-Version: chartMinkowski (RT b D u) (RT b D v) = chartMinkowski u v.
- `CarmenCore.quarter_flips_difference` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (x : ℝ × ℝ), CarmenCore.phaseMetric (CarmenCore.quarter x) = -CarmenCore.phaseMetric x`
  - Begründung: phaseMetric (quarter x) = −phaseMetric x ist Q_L(Jx) = −Q_L(x).

## D076-C055 (D076)

Aussage: Ausschlusssatz: Sei Q(x,y) = a·x^2 + 2b·xy + d·y^2 eine reelle symmetrische quadratische Form, invariant unter J und einem nichttrivialen M_beta(D) mit beta ≠ 0, D ≠ 0. Dann ist Q = 0 (a = b = d = 0); eine gemeinsame nichttriviale feste symmetrische Bilinearform existiert nicht.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.no_common_nonzero_form` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b d β D : ℝ),
  D ≠ 0 →
    β ≠ 0 →
      (∀ (x : ℝ × ℝ), CarmenCore.qform a b d (CarmenCore.quarter x) = CarmenCore.qform a b d x) →
        (∀ (x : ℝ × ℝ), CarmenCore.qform a b d (CarmenCore.relativeTransfer β D x) = CarmenCore.qform a b d x) →
          a = 0 ∧ b = 0 ∧ d = 0`
  - Begründung: D ≠ 0, beta ≠ 0, qform-invariant unter quarter und relativeTransfer → a = b = d = 0 ist derselbe Ausschlusssatz.
- `CarmenCore.quarter_invariant_form` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b d : ℝ), (∀ (x : ℝ × ℝ), CarmenCore.qform a b d (CarmenCore.quarter x) = CarmenCore.qform a b d x) → a = d ∧ b = 0`
  - Begründung: der erste Beweisschritt (J-Invarianz → a = d, b = 0) als eigener Satz.

## D076-C057 (D076)

Aussage: Definition: vier gleichberechtigte orthogonale Labels e_j in R^4 mit Standardskalarprodukt liefern die zentrierten Vektoren v_j = (2/sqrt(3))·(e_j − (1/4)·1) und den Unterraum V = {x in R^4 : Summe x_j = 0}.

Status DEFINITION, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.labelVector.eq_1` – **DIFFERENT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (i k : Fin 4), CarmenCore.labelVector i k = if i = k then 3 else -1`
  - Begründung: Lean realisiert dieselbe Simplex-Geometrie über labelVector (Werte 3, −1) mit gram-Normalisierung /12 statt über die expliziten Vektoren v_j = (2/√3)(e_j − 1/4); die Vektoren selbst und V sind nicht als solche definiert.

## D076-C058 (D076)

Aussage: V wird bijektiv durch (a,b,c,−a−b−c) parametrisiert; seine Dimension ist drei.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.centered_chart` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (a b c : ℝ), ∑ i, CarmenCore.centeredChart a b c i = 0`
  - Begründung: centeredChart a b c = ![a, b, c, −a−b−c] hat Koordinatensumme null.
- `CarmenCore.centered_chart_injective` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (a b c A B C : ℝ), CarmenCore.centeredChart a b c = CarmenCore.centeredChart A B C → a = A ∧ b = B ∧ c = C`
  - Begründung: Injektivität der Parametrisierung.
- `CarmenCore.centered_chart_surjective` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (x : Fin 4 → ℝ), ∑ i, x i = 0 → CarmenCore.centeredChart (x 0) (x 1) (x 2) = x`
  - Begründung: Surjektivität: jeder Vektor x mit Summe null ist centeredChart (x 0) (x 1) (x 2).

## D076-C059 (D076)

Aussage: Die Gram-Matrix der zentrierten Vektoren hat Diagonale eins und Offdiagonale −1/3; das ist die Geometrie eines regulären Simplex (Tetraeders). Das Ergebnis setzt die gleichberechtigte euklidische Darstellung voraus und identifiziert V nicht mit messbarem physikalischem Raum.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.label_gram` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (i j : Fin 4), CarmenCore.gram i j = if i = j then 1 else -1 / 3`
  - Begründung: gram i j = if i = j then 1 else −1/3 ist genau die Gram-Matrix-Aussage.
- `CarmenCore.label_unit` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (i : Fin 4), CarmenCore.gram i i = 1`
  - Begründung: gram i i = 1 (Diagonale eins).
- `CarmenCore.label_offdiag` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (i j : Fin 4), i ≠ j → CarmenCore.gram i j = -1 / 3`
  - Begründung: gram i j = −1/3 für i ≠ j.

## D076-C060 (D076)

Aussage: Für die allgemeine zyklisch symmetrische Gram-Matrix G(p,q) mit 1+2p+q = 0: Eigenwerte 0, 2+2p, 2+2p, −4p; positiv semidefinit genau für −1 ≤ p ≤ 0; Rang drei für −1 < p < 0; bei p = 0, q = −1 Rang zwei (ebener Vierzyklus); der reguläre Simplex ist nur der Spezialfall p = q = −1/3.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.cyclic_decomposition` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (p q a b c d : ℝ),
  CarmenCore.cyclicQ p q a b c d =
    (1 + 2 * p + q) / 4 * (a + b + c + d) ^ 2 + (1 - q) / 2 * ((a - c) ^ 2 + (b - d) ^ 2) +
      (1 - 2 * p + q) / 4 * (a - b + c - d) ^ 2`
  - Begründung: die Quadratformzerlegung von cyclicQ entspricht als Inhalt der Eigenwertstruktur (drei Moden mit Koeffizienten (1+2p+q)/4, (1−q)/2, (1−2p+q)/4).
- `CarmenCore.cyclic_family_nonnegative` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (p a b c d : ℝ), -1 ≤ p → p ≤ 0 → 0 ≤ CarmenCore.cyclicQ p (-1 - 2 * p) a b c d`
  - Begründung: nur eine Richtung der PSD-Charakterisierung: −1 ≤ p ≤ 0 → 0 ≤ Q; die Umkehrung (PSD → −1 ≤ p ≤ 0) fehlt.
- `CarmenCore.cyclic_strict_centered` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (p a b c d : ℝ),
  -1 < p → p < 0 → a + b + c + d = 0 → a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 → 0 < CarmenCore.cyclicQ p (-1 - 2 * p) a b c d`
  - Begründung: Positivität auf dem zentrierten Raum für −1 < p < 0 (Rang-drei-Anteil).
- `CarmenCore.cyclic_planar_countermodel` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (a b c d : ℝ), CarmenCore.cyclicQ 0 (-1) a b c d = (a - c) ^ 2 + (b - d) ^ 2`
  - Begründung: p = 0, q = −1: Q = (a−c)^2 + (b−d)^2, der ebene Vierzyklus in Quadratform.
- `CarmenCore.equal_pairs_select_tetrahedron` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (p q : ℝ), 1 + 2 * p + q = 0 → p = q → p = -1 / 3 ∧ q = -1 / 3`
  - Begründung: p = q mit Zentrierung → p = q = −1/3.

## D076-C061 (D076)

Aussage: Für die Koordinatenaktion (a,b,c,d) ↦ (b,c,d,a) transformieren die Moden (a−c, b−d, a−b+c−d) zu (b−d, −(a−c), −(a−b+c−d)); die Determinante auf V ist −1, nach zwei Schritten +1; der einzelne Zyklus ist in dieser Darstellung keine orientierungserhaltende 3D-Rotation.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.cyclic_relative_mode_action` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b c d : ℝ), (b - d, c - a, b - c + d - a) = (b - d, -(a - c), -(a - b + c - d))`
  - Begründung: (b−d, c−a, b−c+d−a) = (b−d, −(a−c), −(a−b+c−d)) ist genau die Modenaktion.
- `CarmenCore.cycle_reverses_volume` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (a b c d e f g h i : ℝ),
  CarmenCore.det3 (-a - d - g) (-b - e - h) (-c - f - i) a b c d e f = -CarmenCore.det3 a b c d e f g h i`
  - Begründung: det3 der zentrierten Kartenaction = −det3 (Vorzeichenumkehr).
- `CarmenCore.cycle_chart_det` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `CarmenCore.det3 (-1) (-1) (-1) 1 0 0 0 1 0 = -1`
  - Begründung: konkreter Wert det3 (−1,−1,−1, 1,0,0, 0,1,0) = −1.

## D076-C062 (D076)

Aussage: Selektionssatz: Unter zusätzlicher Invarianz der quadratischen Form unter der aktiven Permutation B = (0 1 3 2) (Koordinaten zu (c,a,d,b)) liefert der Testvektor (1,1,0,0) 2+2p = 2+2q, also p = q; mit der Zentrierung 1+2p+q = 0 folgt p = q = −1/3 und lambda_1 = lambda_2 = lambda_3 = 4/3.

Status CONDITIONAL, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.second_cycle_selects_equal_pairs` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (p q : ℝ), (∀ (a b c d : ℝ), CarmenCore.cyclicQ p q a b c d = CarmenCore.cyclicQ p q c a d b) → p = q`
  - Begründung: cyclicQ p q a b c d = cyclicQ p q c a d b (∀ a b c d) → p = q ist derselbe Selektionsschritt (bewiesen mit demselben Testvektor (1,1,0,0)).
- `CarmenCore.equal_pairs_select_tetrahedron` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhaseGeometry`)
  - Typ: `∀ (p q : ℝ), 1 + 2 * p + q = 0 → p = q → p = -1 / 3 ∧ q = -1 / 3`
  - Begründung: 1+2*p+q = 0 ∧ p = q → p = q = −1/3 ist die Zentrierungsfolge.
- `CarmenCore.two_cycles_select_tetrahedron` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (p q : ℝ),
  1 + 2 * p + q = 0 →
    (∀ (a b c d : ℝ), CarmenCore.cyclicQ p q a b c d = CarmenCore.cyclicQ p q c a d b) → p = -1 / 3 ∧ q = -1 / 3`
  - Begründung: die kombinierte Aussage als eigener Satz.
- `CarmenCore.two_cycle_equal_modes` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (p q : ℝ),
  1 + 2 * p + q = 0 →
    (∀ (a b c d : ℝ), CarmenCore.cyclicQ p q a b c d = CarmenCore.cyclicQ p q c a d b) →
      1 - q = 4 / 3 ∧ 1 - 2 * p + q = 4 / 3`
  - Begründung: 1−q = 4/3 ∧ 1−2*p+q = 4/3 sind die drei gleich großen Eigenwerte 4/3 auf V.

## D076-C065 (D076)

Aussage: Die Gruppengeschwindigkeitsrelation v_g = L·f/N impliziert v_g/f = L/N und zusammen mit E = hf die Identität E = h·v_g·N/L; die Längenskala L bleibt zu bestimmen.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.traversal_energy` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (L f N h : ℝ), L ≠ 0 → N ≠ 0 → h * CarmenCore.traversal L f N * N / L = h * f`
  - Begründung: h*traversal L f N*N/L = h*f ist genau die Identität E = h·v_g·N/L.
- `CarmenCore.traversal.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (L f N : ℝ), CarmenCore.traversal L f N = L * f / N`
  - Begründung: traversal L f N = L*f/N definiert die v_g-Relation.

## D076-C066 (D076)

Aussage: Wird N' = N_0·lambda'/lambda aus bereits gemessenen Wellenlängen berechnet und f = c/lambda eingesetzt, ist die Rückgewinnung von f' = c/lambda' keine unabhängige Spektralvorhersage.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.wavelength_substitution` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (N0 old new f : ℝ), N0 ≠ 0 → old ≠ 0 → new ≠ 0 → f * N0 / CarmenCore.countFromWavelength N0 old new = f * old / new`
  - Begründung: f*N0/countFromWavelength N0 old new = f*old/new ist die Substitutionsidentität.
- `CarmenCore.wavelength_input_reproduces_c_over_lambda` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (N0 old new c : ℝ), N0 ≠ 0 → old ≠ 0 → new ≠ 0 → c / old * N0 / CarmenCore.countFromWavelength N0 old new = c / new`
  - Begründung: mit f = c/old reproduziert die Rechnung exakt c/new.
- `CarmenCore.countFromWavelength` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 33)`
  - Begründung: countFromWavelength N0 old new = N0*new/old definiert N'.

## D076-C067 (D076)

Aussage: Radiale Phasenlatenz: Für festes k wird k_eff = k·s(r); im koordinatenbezogenen Modell gilt t_12 = c^{−1}·Integral s(r) dr von r_1 bis r_2. Das Integral ist pfadadditiv; eine reine Koordinatenumparametrisierung ist keine neue physikalische Geometrie.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.finite_path_time` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (n : ℕ) (s : ℕ → ℝ) (c : ℝ), ∑ j ∈ Finset.range n, s j / c = (∑ j ∈ Finset.range n, s j) / c`
  - Begründung: diskrete Pfadadditivität sum (s j / c) = (sum s j)/c; das kontinuierliche Integral ist nicht formalisiert.

## D076-C068 (D076)

Aussage: Im metrischen Vergleichsmodell dσ^2 = −D^2c^2dt^2 + L_r^2dr^2 + … ist der optische Faktor s_opt = L_r/D. Wird s_opt = S und D = 1/S gesetzt, folgt L_r = 1; wird dagegen der physikalische Längenfaktor gleich s_opt gesetzt, folgt bei Nichtentartung D = 1. Diese Definitionen dürfen nicht vermischt werden.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.rsg_inverse_rate_flat_radial_ruler` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (S D Lr : ℝ), S ≠ 0 → D ≠ 0 → D = 1 / S → S = CarmenCore.opticalFactor Lr D → Lr = 1`
  - Begründung: S ≠ 0, D ≠ 0, D = 1/S, S = opticalFactor Lr D → Lr = 1 ist die erste Variante.
- `CarmenCore.optical_and_ruler_not_both_same` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (s D : ℝ), s ≠ 0 → D ≠ 0 → CarmenCore.opticalFactor s D = s → D = 1`
  - Begründung: opticalFactor s D = s bei s ≠ 0, D ≠ 0 → D = 1 ist die zweite Variante.
- `CarmenCore.optical_to_ruler` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (s Lr D : ℝ), D ≠ 0 → s = CarmenCore.opticalFactor Lr D → Lr = s * D`
  - Begründung: Umkehrbeziehung Lr = s*D zwischen optischem und Längenfaktor.
- `CarmenCore.opticalFactor.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Traversal`)
  - Typ: `∀ (Lr D : ℝ), CarmenCore.opticalFactor Lr D = Lr / D`
  - Begründung: opticalFactor Lr D = Lr/D definiert s_opt.

## D076-C069 (D076)

Aussage: Ausschluss: Eine skalare Segmentierungsdifferenz kann in einem spiegelsymmetrischen Modell keine eindeutige nichtnullige spiegelungsungerade Bewegungsrichtung liefern; für gerichtete Bewegung muss ein strukturiertes Gesetz hinzukommen.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.odd_scalar_selection_zero` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (F : ℝ → ℝ) (x : ℝ), F x = -F x → F x = 0`
  - Begründung: der Kern des Spiegelungsarguments: F x = −F x zwingt F x = 0 (ungerade Skala null).
- `CarmenCore.same_mismatch_opposite_velocity` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (v : ℝ), v ≠ 0 → v ^ 2 = (-v) ^ 2 ∧ v ≠ -v`
  - Begründung: Instanz: v^2 = (−v)^2 und v ≠ −v illustriert, dass gleiche Beträge keine Richtung fixieren.

## D076-C070 (D076)

Aussage: Ausschluss: Eine gewöhnliche differenzierbare Abbildung zweier unabhängiger Parameter hat lokal höchstens Rang zwei; deshalb belegen die erzeugten zeitlichen Interferenzmuster nicht schon eine lokale dreidimensionale physikalische Geometrie.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.two_coordinate_det_zero` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (a b c d e f x y z u v w : ℝ),
  CarmenCore.det3 (a * x + b * u) (a * y + b * v) (a * z + b * w) (c * x + d * u) (c * y + d * v) (c * z + d * w)
      (e * x + f * u) (e * y + f * v) (e * z + f * w) =
    0`
  - Begründung: beweist det3 = 0 für eine 3×3-Matrix, deren Zeilen aus nur zwei Parametervektoren linear kombiniert sind; die allgemeine differentielle Rang-Aussage ist nicht formalisiert.

## D076-C071 (D076)

Aussage: Anforderungen an ein Resonanzmodell: eindeutig definierter Erzeugungsoperator, Energienormierung, Erhaltungssätze und Stabilitätskriterien. Die dimensionslose Zahl N ersetzt nicht die Federkonstante in einer elastischen Energie K·N·s^2/2.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.elasticEnergy.eq_1` – **DEFINITION_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (K N s : ℝ), CarmenCore.elasticEnergy K N s = K * N * s ^ 2 / 2`
  - Begründung: Lean definiert die elastische Energie auf dieselbe Weise, beweist aber nichts über die Aussage; die sachlichen Zuordnungen bleiben elastic_energy_scale (PART) und elastic_mass_calibration_free (WEAKER)
- `CarmenCore.elastic_energy_scale` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (K N s a : ℝ), CarmenCore.elasticEnergy (a * K) N s = a * CarmenCore.elasticEnergy K N s`
  - Begründung: elasticEnergy (a*K) N s = a*elasticEnergy K N s zeigt die freie Skalierung in K.
- `CarmenCore.elastic_mass_calibration_free` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `CarmenCore.elasticEnergy 1 4 1 ≠ CarmenCore.elasticEnergy 2 4 1`
  - Begründung: Instanz: elasticEnergy 1 4 1 ≠ elasticEnergy 2 4 1 (N fixiert K nicht).

## D076-C072 (D076)

Aussage: Eine duale Skala c^2/v erfüllt die Produktidentität v·(c^2/v) = c^2 und ist für 0 < v < c größer als c; daraus folgt keine Signalgeschwindigkeit.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.dual_product` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (c v : ℝ), v ≠ 0 → v * CarmenCore.dualScale c v = c ^ 2`
  - Begründung: v*dualScale c v = c^2 ist die Produktidentität.
- `CarmenCore.dual_outside_light_scale` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (c v : ℝ), 0 < v → v < c → c < CarmenCore.dualScale c v`
  - Begründung: 0 < v → v < c → c < dualScale c v ist die Größer-als-c-Aussage.
- `CarmenCore.dual_involution` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (c v : ℝ), c ≠ 0 → v ≠ 0 → CarmenCore.dualScale c (CarmenCore.dualScale c v) = v`
  - Begründung: Involutionsstruktur der dualen Skala.
- `CarmenCore.dual_redshift_square` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (c v : ℝ), c ≠ 0 → v ≠ 0 → 1 - (c / CarmenCore.dualScale c v) ^ 2 = 1 - (v / c) ^ 2`
  - Begründung: rotverschiebungsäquivalente Umformung mit der dualen Skala.

## D076-C073 (D076)

Aussage: Ausschluss: Eine positive lokale Uhrenrate allein beweist weder das Fehlen globaler Horizonte noch Geodätenvollständigkeit.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.static_null_relation` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (A L v c : ℝ), L ≠ 0 → L * v = A * c → v = A * c / L`
  - Begründung: die algebraische statische Nullbedingung L*v = A*c → v = A*c/L mit unabhängigem radialen Länge-Faktor L.
- `CarmenCore.same_lapse_different_null_speeds` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `1 * 1 / 1 ≠ 1 * 1 / 2`
  - Begründung: Instanz: gleiche Lapse, verschiedene Nullgeschwindigkeiten (1·1/1 ≠ 1·1/2).

## D076-C076 (D076)

Aussage: Ein gemeinsamer positiver Redshift skaliert alle Frequenzen gleichermaßen; relative Modenverhältnisse und Ordnung bleiben unverändert. Eine echte Spektralselektion braucht darüber hinausgehende Effekte und eine vorher festgelegte Teststatistik; der eingefrorene P5-Operator wird in diesem Core nicht neu konstruiert.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.common_redshift_ratio` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (D a b : ℝ), D ≠ 0 → b ≠ 0 → D * a / (D * b) = a / b`
  - Begründung: (D*a)/(D*b) = a/b bei D ≠ 0, b ≠ 0 ist der Erhalt der Modenverhältnisse.
- `CarmenCore.common_redshift_preserves_order` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Frequency`)
  - Typ: `∀ (D a b : ℝ), 0 < D → (D * a < D * b ↔ a < b)`
  - Begründung: 0 < D → (D*a < D*b ↔ a < b) ist der Erhalt der Ordnung.

## D076-C082 (D076)

Aussage: V14: Für ideal geführten Umlauf mit T_± = T_0/(1∓beta) gelten G = (T_+ + T_−)/(2T_0) = 1/(1−beta^2) und H = (T_+ − T_−)/(2T_0) = beta/(1−beta^2); die Reihe von G enthält alle geraden, die von H alle ungeraden Potenzen mit Koeffizient eins; Umkehrung: beta = H/G, T_± = T_0(G ± H), G^2 − H^2 = G (die dritte Gleichung ist ein algebraisches Konsistenzkriterium für normierte ideale Laufzeiten, gilt nicht ohne Normierung für beliebige Eigenlaufzeiten).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_reconstruct_beta` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartOdd b / CarmenCore.chartEven b = b`
  - Begründung: chartOdd b / chartEven b = b ist beta = H/G.
- `CarmenCore.chart_norm_hyperbola` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartEven b ^ 2 - CarmenCore.chartOdd b ^ 2 = CarmenCore.chartEven b`
  - Begründung: chartEven^2 − chartOdd^2 = chartEven ist G^2 − H^2 = G.
- `CarmenCore.chart_directed_plus` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartEven b + CarmenCore.chartOdd b = 1 / (1 - b)`
  - Begründung: chartEven + chartOdd = 1/(1−b) ist T_+/T_0 = G + H.
- `CarmenCore.chart_directed_minus` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartEven b - CarmenCore.chartOdd b = 1 / (1 + b)`
  - Begründung: chartEven − chartOdd = 1/(1+b) ist T_−/T_0 = G − H.
- `CarmenCore.chartEven.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), CarmenCore.chartEven b = 1 / (1 - b ^ 2)`
  - Begründung: chartEven b = 1/(1−b^2) definiert G.
- `CarmenCore.chartOdd.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), CarmenCore.chartOdd b = b / (1 - b ^ 2)`
  - Begründung: chartOdd b = b/(1−b^2) definiert H.

## D076-C083 (D076)

Aussage: Isotrope Reihe: Für gleichmäßige Richtungsverteilung (x = cos theta mit Verteilung dx/2 auf [−1,1]) gilt I(beta) = (1/2)∫_{−1}^1 dx/(1−beta x) = ∫_0^1 dx/(1−beta^2 x^2) = Summe beta^{2k}/(2k+1) = artanh(beta)/beta mit I(0) = 1; die Paarung x, −x liefert die zweite Darstellung; auf |beta| ≤ r < 1 konvergiert die geometrische Entwicklung gleichmäßig und absolut, daher gliedweise Integration; die Stammfunktion liefert die letzte Gleichheit für beta ≠ 0, der stetige Grenzwert folgt aus dem Integral.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_beta_isotropic` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), b * CarmenCore.chartIsotropic b = CarmenCore.chartEta b`
  - Begründung: b * chartIsotropic b = chartEta b ist die geschlossene Form eta = beta·I(beta) mit chartIsotropic b = artanh(b)/b.
- `CarmenCore.chart_isotropic_zero` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `CarmenCore.chartIsotropic 0 = 1`
  - Begründung: chartIsotropic 0 = 1 ist I(0) = 1.
- `CarmenCore.chartIsotropic.eq_1` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), CarmenCore.chartIsotropic b = if b = 0 then 1 else CarmenCore.chartEta b / b`
  - Begründung: Definition chartIsotropic b = if b = 0 then 1 else chartEta b/b; die Integral- und Reihendarstellung sind laut Lean-Kommentar eine separate Formalisierungsoption.

## D076-C084 (D076)

Aussage: Volterra-Identität: Substitution u = beta x ergibt I(beta) = (1/beta)·Integral_0^beta G(u) du (bei beta = 0 durch G(0) fortgesetzt) und G(beta) = d/dbeta[beta·I(beta)]; die zweite Formel folgt aus dem Hauptsatz; somit ist G = I + beta·I'.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_beta_isotropic_derivative` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → HasDerivAt (fun x => x * CarmenCore.chartIsotropic x) (CarmenCore.chartEven b) b`
  - Begründung: HasDerivAt (fun x => x*chartIsotropic x) (chartEven b) b ist genau G(beta) = d/dbeta[beta·I(beta)] mit chartEven b = 1/(1−b^2).

## D076-C085 (D076)

Aussage: Allgemeiner Brückensatz: Für stetiges F auf (−1,1) definiere VF(b) = ∫_0^1 F(bx) dx; dann ist b·VF(b) = ∫_0^b F(u) du und (b·VF)' = F; umgekehrt gilt V[(bJ)'] = J für stetiges J mit bJ(b) stetig differenzierbar (Integrationskonstante bei null ist null). Auf geraden analytischen Funktionen ist die Koeffizientenabbildung Summe a_k b^{2k} ↔ Summe a_k/(2k+1)·b^{2k} bijektiv; der Konvergenzradius bleibt erhalten, da (2k+1)^{1/(2k)} → 1. Die Inversion ist nicht gleichmäßig stabil gegen beliebige Messfehler (Beispiel J_n(b) = cos(nb)/n mit kleiner Supremumsnorm, aber nichtkleinem (bJ_n)').

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_coeff_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (k : ℕ) (a : ℝ), (2 * ↑k + 1) * (a / (2 * ↑k + 1)) = a`
  - Begründung: (2k+1)*(a/(2k+1)) = a ist die Bijektion der Koeffizienten (Vorwärtsrichtung).
- `CarmenCore.chart_coeff_roundtrip` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (k : ℕ) (a : ℝ), (2 * ↑k + 1) * a / (2 * ↑k + 1) = a`
  - Begründung: ((2k+1)*a)/(2k+1) = a (Rückrichtung der Koeffizientenbijektion).
- `CarmenCore.chart_geom_finite_remainder` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ) (n : ℕ), (1 - b ^ 2) * CarmenCore.chartGeom b n = 1 - (b ^ 2) ^ n`
  - Begründung: endliche geometrische Restformel als Hilfsresultat; das Volterra-Theorem selbst (Integral und Ableitung für stetiges F) ist nicht formalisiert.

## D076-C086 (D076)

Aussage: Endliche Reihen: Für n ≥ 1 sei I_n = Summe_{k<n} b^{2k}/(2k+1) und G_n = Summe_{k<n} b^{2k}; exakt gilt (b·I_n)' = G_n und (1−b^2)·G_n = 1−b^{2n}; aus der positiven Restreihe folgt für |b| < 1: 0 ≤ I − I_n ≤ b^{2n}/((2n+1)(1−b^2)) und G − G_n = b^{2n}/(1−b^2). Die Schranken enthalten keine asymptotische Vernachlässigung.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_geom_finite_remainder` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ) (n : ℕ), (1 - b ^ 2) * CarmenCore.chartGeom b n = 1 - (b ^ 2) ^ n`
  - Begründung: (1−b^2)*chartGeom b n = 1−(b^2)^n ist die zweite Exaktgleichung.
- `CarmenCore.chart_series_reverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ) (n : ℕ), CarmenCore.chartSeries (-b) n = CarmenCore.chartSeries b n`
  - Begründung: chartSeries (−b) n = chartSeries b n (Geradheit der endlichen Reihe I_n).
- `CarmenCore.chart_series_zero` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (n : ℕ), 0 < n → CarmenCore.chartSeries 0 n = 1`
  - Begründung: chartSeries 0 n = 1 für n > 0 (Startwert).

## D076-C087 (D076)

Aussage: Cayley-Karte: eta = artanh(beta) = beta·I(beta) und eta' = G; der positive Laufzeitquotient R = T_+/T_− ist eine Cayley-bzw. Möbius-Transformation: R = (1+beta)/(1−beta) = e^{2eta}, beta = (R−1)/(R+1) = tanh eta, eta = (1/2)·log R; die Karte bildet (−1,1) bijektiv auf (0,∞) ab (algebraische Form der Smith-Chart-Abbildung, nicht das vollständige komplexe Hochfrequenz-Smith-Diagramm).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_eta_exp_ratio` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → Real.exp (2 * CarmenCore.chartEta b) = CarmenCore.chartRatio b`
  - Begründung: exp(2*chartEta b) = chartRatio b ist R = e^{2eta}.
- `CarmenCore.chart_inverse_ratio` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartInverse (CarmenCore.chartRatio b) = b`
  - Begründung: chartInverse (chartRatio b) = b ist beta = (R−1)/(R+1).
- `CarmenCore.chart_ratio_inverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (r : ℝ), 0 < r → CarmenCore.chartRatio (CarmenCore.chartInverse r) = r`
  - Begründung: chartRatio (chartInverse r) = r für r > 0.
- `CarmenCore.chart_inverse_sublight` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (r : ℝ), 0 < r → |CarmenCore.chartInverse r| < 1`
  - Begründung: |chartInverse r| < 1 für 0 < r: Rückrichtung (0,∞) → (−1,1).
- `CarmenCore.chart_ratio_positive` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → 0 < CarmenCore.chartRatio b`
  - Begründung: 0 < chartRatio b für |b| < 1: Bild liegt in (0,∞).
- `CarmenCore.chartRatio.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), CarmenCore.chartRatio b = (1 + b) / (1 - b)`
  - Begründung: chartRatio b = (1+b)/(1−b) definiert die Cayley-Karte.

## D076-C088 (D076)

Aussage: Im kollinearen relativistischen Vergleichsmodell entspricht der Kartenwechsel dem Addieren von Rapiditäten: eta_12 = eta_1 + eta_2, R_12 = R_1·R_2, beta_12 = (beta_1 + beta_2)/(1 + beta_1·beta_2); die dritte Identität folgt durch Einsetzen von R_1·R_2 in die Umkehrformel; Umkehr bedeutet R ↦ R^{−1} und eta ↦ −eta. Die physikalische Anwendung setzt die kollineare Lorentz-Kompositionsregel bzw. die Transferhypothesen voraus; die algebraische Karte allein beweist sie nicht für SSZ.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_ratio_composition` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (a b : ℝ),
  |a| < 1 →
    |b| < 1 →
      1 + a * b ≠ 0 →
        1 - (a + b) / (1 + a * b) ≠ 0 →
          CarmenCore.chartRatio ((a + b) / (1 + a * b)) = CarmenCore.chartRatio a * CarmenCore.chartRatio b`
  - Begründung: chartRatio ((a+b)/(1+a*b)) = chartRatio a * chartRatio b ist R_12 = R_1·R_2 mit beta_12 = (a+b)/(1+ab).
- `CarmenCore.chart_ratio_reverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartRatio (-b) * CarmenCore.chartRatio b = 1`
  - Begründung: Umkehr: chartRatio(−b)·chartRatio(b) = 1.

## D076-C089 (D076)

Aussage: I ist gerade (I(−beta) = I(beta)) und bestimmt daher nicht das Vorzeichen, aber den Betrag eindeutig: mit z = beta^2 und J(z) = Summe z^k/(2k+1) auf 0 ≤ z < 1 gilt J'(z) ≥ 1/3; die Reihe ist auf kompakten Teilintervallen differenzierbar, J(z) → ∞ bei z ↑ 1 (aus dem Logarithmus in der I-Formel); somit ist J: [0,1) → [1,∞) streng monoton bijektiv; bei I = 1 ist beta = 0, sonst liefert Bisektion in z die eindeutige positive Wurzel; ein separates Vorzeichen sigma oder der gerichtete Anteil H ergibt beta = sigma·sqrt(z).

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_isotropic_reverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), CarmenCore.chartIsotropic (-b) = CarmenCore.chartIsotropic b`
  - Begründung: chartIsotropic (−b) = chartIsotropic b ist die Geradheit I(−b) = I(b).
- `CarmenCore.chart_isotropic_noninjective` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `¬Function.Injective CarmenCore.chartIsotropic`
  - Begründung: chartIsotropic ist nicht injektiv: das Vorzeichen ist nicht bestimmt.
- `CarmenCore.chart_even_noninjective` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `¬Function.Injective CarmenCore.chartEven`
  - Begründung: chartEven ist nicht injektiv (dieselbe Aussage für G).
- `CarmenCore.chart_series_reverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ) (n : ℕ), CarmenCore.chartSeries (-b) n = CarmenCore.chartSeries b n`
  - Begründung: Geradheit der endlichen Reihenabschnitte.

## D076-C093 (D076)

Aussage: Verlustfreie Rekonstruktion: Für positive Daten p = tau_+, m = tau_− setze h = D·T_0; im idealen Modell p = h/(1−beta), m = h/(1+beta) folgt durch Addition der Kehrwerte und Bildung des Differenzenquotienten beta = (p−m)/(p+m), h = 2pm/(p+m), D = h/T_0; umgekehrt reproduzieren die inversen Formeln exakt p, m; die Karte (p,m) ↔ (beta,h) ist bijektiv zwischen (0,∞)^2 und (−1,1)×(0,∞).

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_measured_inverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (p m : ℝ), 0 < p → 0 < m → CarmenCore.chartInverse (p / m) = (p - m) / (p + m)`
  - Begründung: chartInverse (p/m) = (p−m)/(p+m) für 0 < p, 0 < m ist die beta-Formel.
- `CarmenCore.chart_reconstruct_common_scale` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (p m : ℝ),
  0 < p → 0 < m → 2 * p * m / (p + m) / (1 - (p - m) / (p + m)) = p ∧ 2 * p * m / (p + m) / (1 + (p - m) / (p + m)) = m`
  - Begründung: (2pm/(p+m))/(1−(p−m)/(p+m)) = p und …/(1+(p−m)/(p+m)) = m: die Reproduktion beider Zeiten.
- `CarmenCore.v15_cartesian_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (p m : ℝ), CarmenCore.v15Null (CarmenCore.v15Cartesian p m).1 (CarmenCore.v15Cartesian p m).2 = (p, m)`
  - Begründung: Lichtkegel-Rundtrip chartPlus/chartMinus: p, m aus (t+x, t−x).
- `CarmenCore.chart_pair_product` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (p m : ℝ), CarmenCore.chartPlus p m ^ 2 - CarmenCore.chartMinus p m ^ 2 = p * m`
  - Begründung: chartPlus^2 − chartMinus^2 = p·m als Hilfsidentität.

## D076-C094 (D076)

Aussage: Das Produkt pm/T_0^2 = D^2·G ist der bekannte SR-Nulltest (eins, wenn D = 1/sqrt(G)); es gilt nur im angenommenen idealen Ringmodell mit konstanter Uhrenrate; das Messpaar erzeugt nicht schon allein eine Lorentz-Uhrenrate.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.clock_pair_product` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ),
  1 - β ≠ 0 → 1 + β ≠ 0 → CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D = D ^ 2 * T ^ 2 / (1 - β ^ 2)`
  - Begründung: clockPlus*clockMinus = D^2*T^2/(1−b^2) ist pm/T_0^2 = D^2/(1−b^2) = D^2·G.

## D076-C095 (D076)

Aussage: Ohne unabhängig bestimmtes T_0 ist nur die gemeinsame Skala h = D·T_0, nicht D einzeln identifizierbar; die normierte Darstellung kann mit eta oder R anstelle von beta verlustfrei gespeichert werden, sofern h erhalten bleibt.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_reconstruct_common_scale` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (p m : ℝ),
  0 < p → 0 < m → 2 * p * m / (p + m) / (1 - (p - m) / (p + m)) = p ∧ 2 * p * m / (p + m) / (1 + (p - m) / (p + m)) = m`
  - Begründung: beweist, dass beta und h gemeinsam p und m reproduzieren; die Nicht-Eindeutigkeit von D bei freiem T_0 ist nicht als eigener Satz vorhanden.

## D076-C102 (D076)

Aussage: In Lichtkegelkoordinaten x^± = x^0 ± x reduziert sich der passive Boost mit r = e^eta auf x^{+'} = r^{−1}·x^+, x^{−'} = r·x^−, und x^{+'}·x^{−'} = x^+·x^− (Intervall erhalten); die inverse Karte ist x^0 = (x^+ + x^−)/2, x = (x^+ − x^−)/2 mit Rücktransformation r^{−1}; die Faktoren multiplizieren sich bei Zusammensetzung kollinearer Boosts; die Cayley-Karte ist auf dem reellen Durchmesser des Smith-Charts exakt.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.v15Scale.eq_1` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (r : ℝ) (z : ℝ × ℝ), CarmenCore.v15Scale r z = (z.1 / r, r * z.2)`
  - Begründung: v15Scale r z = (z.1/r, r*z.2) definiert genau die Lichtkegel-Transformation (x^+, x^−) ↦ (r^{−1}x^+, r x^−).
- `CarmenCore.v15_scale_interval` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (r : ℝ), r ≠ 0 → ∀ (z : ℝ × ℝ), (CarmenCore.v15Scale r z).1 * (CarmenCore.v15Scale r z).2 = z.1 * z.2`
  - Begründung: (v15Scale r z).1 * (v15Scale r z).2 = z.1*z.2 ist die Intervallerhaltung.
- `CarmenCore.v15_scale_comp` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (r s : ℝ) (z : ℝ × ℝ), CarmenCore.v15Scale r (CarmenCore.v15Scale s z) = CarmenCore.v15Scale (r * s) z`
  - Begründung: v15Scale r (v15Scale s z) = v15Scale (r*s) z: die Faktoren multiplizieren sich.
- `CarmenCore.v15_scale_inverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (r : ℝ), r ≠ 0 → ∀ (z : ℝ × ℝ), CarmenCore.v15Scale r⁻¹ (CarmenCore.v15Scale r z) = z`
  - Begründung: v15Scale r^{−1} (v15Scale r z) = z ist die Rücktransformation.
- `CarmenCore.v15_null_inverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (t x : ℝ), CarmenCore.v15Cartesian (CarmenCore.v15Null t x).1 (CarmenCore.v15Null t x).2 = (t, x)`
  - Begründung: v15Null t x = (t+x, t−x) und v15Cartesian rekonstruieren (t, x): die inverse Karte.
- `CarmenCore.v15_null_interval` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (t x : ℝ), (CarmenCore.v15Null t x).1 * (CarmenCore.v15Null t x).2 = t ^ 2 - x ^ 2`
  - Begründung: (v15Null t x).1*(v15Null t x).2 = t^2 − x^2: das Minkowski-Intervall in Lichtkegelkoordinaten.
- `CarmenCore.v15_boost_null` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ),
  CarmenCore.v15Null (CarmenCore.v15Boost g s t x).1 (CarmenCore.v15Boost g s t x).2 =
    ((g - s) * (t + x), (g + s) * (t - x))`
  - Begründung: der Boost in Lichtkegelform mit Faktoren (g−s), (g+s).

## D076-C103 (D076)

Aussage: Definition: Sei u = (g, z) ein zukünftiger Einheitszeitvektor (g > 0, g^2 − z^2 = 1). Der aktive kanonische Boost aus dem Ruhesystem ist B(u) = [[g, z^T],[z, I_3 + z·z^T/(1+g)]]. Mit z = g·beta gilt g = cosh eta_0, eta_0 = |beta|·I(|beta|); bei beta = 0 ist B = I_4; sonst gibt die Einheitsrichtung beta-hat zusätzlich zur Rapidität den Boost vollständig an.

Status DEFINITION, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15Boost.eq_1` – **DIFFERENT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ), CarmenCore.v15Boost g s t x = (g * t - s * x, g * x - s * t)`
  - Begründung: v15Boost g s (t,x) = (g*t−s*x, g*x−s*t) ist die 2×2-Variante desselben Boosts auf dem Slice (t, x); die dreidimensionale Blockkonstruktion mit I_3 + z z^T/(1+g) ist nicht definiert.

## D076-C104 (D076)

Aussage: Lorentzeigenschaft: Der räumliche Block C = I_3 + z z^T/(1+g) erfüllt C z = g z und C^2 = I_3 + z z^T (da z^2 = g^2−1); damit ergibt die Blockmultiplikation B^T·J_4·B = J_4; auf dem zweidimensionalen Unterraum aus Zeitachse und z wirkt B als [[g, |z|],[|z|, g]], auf dem orthogonalen Komplement als Identität; folglich det B = g^2 − z^2 = 1, B e_0 = u und B^{−1} = J_4 B^T J_4; der Boost ist invertierbar und liegt in SO^+(1,3).

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_boost_interval` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ),
  g ^ 2 - s ^ 2 = 1 → (CarmenCore.v15Boost g s t x).1 ^ 2 - (CarmenCore.v15Boost g s t x).2 ^ 2 = t ^ 2 - x ^ 2`
  - Begründung: g^2 − s^2 = 1 → Intervallerhaltung des 2×2-Boosts: der Zeitslice-Kern des Lorentzbeweises.
- `CarmenCore.v15_boost_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ),
  g ^ 2 - s ^ 2 = 1 →
    CarmenCore.v15Boost g (-s) (CarmenCore.v15Boost g s t x).1 (CarmenCore.v15Boost g s t x).2 = (t, x)`
  - Begründung: v15Boost g (−s) ist die Inverse auf dem Slice.
- `CarmenCore.v15_boost_comp` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s a b t x : ℝ),
  CarmenCore.v15Boost g s (CarmenCore.v15Boost a b t x).1 (CarmenCore.v15Boost a b t x).2 =
    CarmenCore.v15Boost (g * a + s * b) (g * b + s * a) t x`
  - Begründung: Zusammensetzung zweier Slice-Boosts mit addierter Rapiditätsstruktur.
- `CarmenCore.v15_boost_factors` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s : ℝ), g ^ 2 - s ^ 2 = 1 → (g - s) * (g + s) = 1`
  - Begründung: (g−s)(g+s) = 1 bei g^2 − s^2 = 1 (Lichtkegelfaktoren).

## D076-C105 (D076)

Aussage: Definition: Für L in SO^+(1,3) und gegebene Ausgangsuhr u ist die kanonische Restrotation W(L,u) = B(Lu)^{−1}·L·B(u) die Wigner-Rotation (für zeitartige Referenzvektoren, ohne Rückgriff auf die masselose Little Group); die algebraische Definition stimmt mit der üblichen Konstruktion über Standardboosts überein.

Status DEFINITION, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_cocycle` – **PREREQUISITE_ONLY** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {G : Type u_1} [inst : Group G] (L2 L1 B0 B1 B2 : G), B2⁻¹ * L2 * B1 * (B1⁻¹ * L1 * B0) = B2⁻¹ * (L2 * L1) * B0`
  - Begründung: das abstrakte Gruppenfaktum hinter der Wigner-Konstruktion ist vorhanden; W selbst ist als Konstruktion nicht in Lean definiert.

## D076-C106 (D076)

Aussage: Die Wigner-Rotation fixiert die Zeitachse: W(L,u)·e_0 = e_0. Die Lorentzbedingung erzwingt die Blockform diag(1, Q) mit Q in SO(3): die erste Spalte ist e_0, die Orthogonalität der übrigen Spalten dazu liefert die erste Zeile, der Restblock ist orthogonal mit Determinante eins.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_rotation_norm` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (a b x y : ℝ), a ^ 2 + b ^ 2 = 1 → (a * x - b * y) ^ 2 + (b * x + a * y) ^ 2 = x ^ 2 + y ^ 2`
  - Begründung: Normerhaltung einer 2D-orthogonalen Restrotation (SO(3)-Eigenschaft im Slice).
- `CarmenCore.v15_rotation_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (a b x y : ℝ),
  a ^ 2 + b ^ 2 = 1 → a * (a * x - b * y) + b * (b * x + a * y) = x ∧ -b * (a * x - b * y) + a * (b * x + a * y) = y`
  - Begründung: Inversität der 2D-Restrotation.

## D076-C107 (D076)

Aussage: Kokyklusgesetz: Für L_1, L_2 gilt W(L_2, L_1·u)·W(L_1, u) = W(L_2·L_1, u) (durch Einfügen von B(L_1u)·B(L_1u)^{−1}); damit können beliebige Folgen nichtkollinearer Transformationen ohne Verlust der Rotationsinformation berechnet werden; es genügt im Allgemeinen nicht, nur die Länge einer Rapidität oder die resultierende Geschwindigkeit zu speichern.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_cocycle` – **STRONGER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {G : Type u_1} [inst : Group G] (L2 L1 B0 B1 B2 : G), B2⁻¹ * L2 * B1 * (B1⁻¹ * L1 * B0) = B2⁻¹ * (L2 * L1) * B0`
  - Begründung: das abstrakte Gruppenlemma (B2^{−1}*L2*B1)*(B1^{−1}*L1*B0) = B2^{−1}*(L2*L1)*B0 gilt in jeder Gruppe und impliziert das Manuskriptgesetz als Instanz (G = SO^+(1,3), B_i = B(L_i u)); die konkrete Instanziierung ist nicht ausgeführt.

## D076-C108 (D076)

Aussage: Exaktes rationales Beispiel: aktiver x-Boost mit beta_1 = 3/5 hat g_1 = 5/4, z_1 = 3/4; darauf ein y-Boost mit beta_2 = 5/13, g_2 = 13/12, z_2 = 5/12; für L = B_2·B_1 ergibt sich Le_0 = (65/48, 3/4, 25/48, 0)^T und W(L, e_0) mit Restblock [[112/113, −15/113],[15/113, 112/113]]; die Rotation ist nichttrivial; 112^2 + 15^2 = 113^2; alle Einträge wurden rational unabhängig berechnet; die umgekehrte Reihenfolge liefert eine andere Lorentztransformation.

Status NUMERICAL_ONLY, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_wigner_example_unit` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `112 ^ 2 / 113 ^ 2 + 15 ^ 2 / 113 ^ 2 = 1`
  - Begründung: 112^2/113^2 + 15^2/113^2 = 1 verifiziert die Orthogonalität der Rotationszeile.
- `CarmenCore.v15_wigner_example_nontrivial` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `15 / 113 ≠ 0`
  - Begründung: 15/113 ≠ 0 verifiziert die Nichttrivialität der Rotation.

## D076-C109 (D076)

Aussage: Definition des erweiterten Zustands: Für normierten zeitartigen Referenzvektor u ist die Einheitssphäre S_u = {n in R^4 : u·n = 0, n·n = 1} (Minkowski-Produkt); der positiv definite Raum u^perp ist der lokale Ruhespace; ein Zusatzprofil ist ein Borel-Wahrscheinlichkeitsmaß mu auf S_u; der erweiterte Zustand kann (X, u, mu) lauten.

Status DEFINITION, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.v15Weighted` – **DIFFERENT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 99)`
  - Begründung: Lean definiert endliche gewichtete Summen v15Weighted w p f = sum i, w i * f (p i) als diskretes Pendant; S_u, Minkowski-Sphärenmaße und Borel-Maße sind nicht definiert.

## D076-C110 (D076)

Aussage: Bildmaßtransport: T_L(X,u,mu) = (LX, Lu, L_*mu) mit (L_*mu)(A) = mu(L^{−1}A). Die Sphäre wird durch L bijektiv auf S_{Lu} abgebildet; für jede messbare integrierbare Testfunktion f gilt das Bildmaß-Integralgesetz; daraus folgt T_{L_2}·T_{L_1} = T_{L_2·L_1} und T_L^{−1} = T_{L^{−1}} (Beweis nur aus Assoziativität und Bijektivität von L). Bei beschrifteten endlichen Profilen werden Labels mitgeführt (n'_j = L n_j, w'_j = w_j); bei unbeschrifteten Maßen sind vor dem Transport verworfene Labels nicht rekonstruierbar.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_weighted_pullback` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (f : δ → ℝ),
  CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p (f ∘ T)`
  - Begründung: endliche gewichtete Version des Bildmaßgesetzes: sum w f∘T = sum w (f∘T) — diskreter Spezialfall der Integralformel.
- `CarmenCore.v15_weighted_roundtrip` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (R : δ → α),
  Function.LeftInverse R T → ∀ (f : α → ℝ), CarmenCore.v15Weighted w (R ∘ T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: endliche Version der Umkehrbarkeit T_L^{−1} = T_{L^{−1}}.
- `CarmenCore.v15_weighted_mass` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ),
  (CarmenCore.v15Weighted w (T ∘ p) fun x => 1) = CarmenCore.v15Weighted w p fun x => 1`
  - Begründung: Masseerhaltung (Gesamtgewicht) beim Transport.
- `CarmenCore.v15_label_roundtrip` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} (p : ι → α) (T : α → δ) (R : δ → α),
  Function.LeftInverse R T → R ∘ T ∘ p = p`
  - Begründung: Label-Rundtrip für beschriftete Profile.

## D076-C111 (D076)

Aussage: In kanonischen Restkoordinaten (n = B(u)(0, xi), |xi| = 1) gilt B(Lu)^{−1}·L·n = W(L,u)(0, xi) = (0, Q(L,u)·xi); die Wigner-Rotation wirkt unmittelbar auf das gesamte Segmentprofil im Restzustandsraum; für mehrere Schritte gewährleistet das Kokyklusgesetz die Konsistenz; die erweiterte Transformation besitzt alle geforderten Gruppen- und Umkehreigenschaften unter der gewählten Definition des Zusatzprofils.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_weighted_invariant` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → α) (f : α → ℝ),
  (∀ (x : α), f (T x) = f x) → CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: gewichtete Invarianzsumme bei gleichzeitiger Transformation von Punkten und Testfunktion — verwandtes endliches Fragment.

## D076-C113 (D076)

Aussage: Momententransport: Es gilt exakt M'_k = L^{⊗k}·M_k und in kanonischen Restkomponenten überline M'_k = Q(L,u)^{⊗k}·überline M_k; der Beweis ist das Bildmaßgesetz und die Linearität von L^{⊗k}; die tensorielle Transformation ist durch L^{−1} bzw. Q^T umkehrbar; Komponenten sind im Allgemeinen nicht invariant, sie werden kovariant transportiert; die vollen Kontraktionen mit der Minkowski-Metrik bleiben invariant.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_weighted_pullback` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (f : δ → ℝ),
  CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p (f ∘ T)`
  - Begründung: endliche Version des Bildmaßarguments (Pullback der Testfunktion); die Tensor-Version L^{⊗k} fehlt.

## D076-C114 (D076)

Aussage: Richtungsfunktion: I_mu(t, e) = Integral dmu(n)/(1 − t·e·n) = Summe t^k·M_k[e^{⊗k}] für e in S_u, |t| < 1; die geometrische Reihe konvergiert für |t| < 1 gleichmäßig in n; die Größe ist relational invariant: I_{L_*mu}(t, Le) = I_mu(t, e). t ist ein unabhängig variiertes dimensionsloses Argument, keine zusätzliche physikalische Geschwindigkeit.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_weighted_invariant` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → α) (f : α → ℝ),
  (∀ (x : α), f (T x) = f x) → CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p f`
  - Begründung: endliche gewichtete Invarianz unter T mit f(Tx) = f x — diskretes Fragment der relationalen Invarianz.

## D076-C119 (D076)

Aussage: Anisotropieformel: Über zwei unabhängige Stichproben n, m desselben Maßes gilt ||M_k||^2 = Doppelintegral (n·m)^k dmu(n)dmu(m); für ungerades k verschwindet der isotrope Tensor, für gerades k ist <M_k, M_k^{iso}> = ||M_k^{iso}||^2 = 1/(k+1) (gleichmäßig isotrope Projektion uniform auf [−1,1]); daher gilt boxed A_k = Doppelintegral (n·m)^k dmu(n)dmu(m) − (0 für k ungerade; 1/(k+1) für k gerade). Das Resultat gilt für positive normierte Gewichte und ganze Momente, nicht für beliebige vorzeichenbehaftete Verteilungen.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_tetra_third_norm` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `1 / 4 + 3 / 4 * (-1 / 3) ^ 3 = 2 / 9`
  - Begründung: die arithmetische Identität 1/4 + 3/4·(−1/3)^3 = 2/9 ist ein konkreter Spezialfall der Formel (k = 3, Tetraeder).
- `CarmenCore.v15_tetra_fourth_norm` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `1 / 4 + 3 / 4 * (-1 / 3) ^ 4 - 1 / 5 = 8 / 135`
  - Begründung: 1/4 + 3/4·(−1/3)^4 − 1/5 = 8/135 ist der konkrete Spezialfall k = 4 inklusive Abzug 1/(k+1).

## D076-C120 (D076)

Aussage: Tetraeder-Beispiel: Für das gleich gewichtete tetraedrische Profil sind n_i·n_i = 1 und n_i·n_j = −1/3 (i ≠ j); somit gilt A_1 = A_2 = 0, A_3 = 2/9 und A_4 = 8/135.

Status NUMERICAL_ONLY, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_tetra_third_norm` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `1 / 4 + 3 / 4 * (-1 / 3) ^ 3 = 2 / 9`
  - Begründung: die Rechenidentität 1/4 + 3/4·(−1/3)^3 = 2/9 trägt den Wert ||M_3||^2 = A_3; die strukturelle Formel (ungerade: isotroper Anteil null) ist nicht formalisiert.
- `CarmenCore.v15_tetra_fourth_norm` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `1 / 4 + 3 / 4 * (-1 / 3) ^ 4 - 1 / 5 = 8 / 135`
  - Begründung: die Rechenidentität 1/4 + 3/4·(−1/3)^4 − 1/5 = 8/135 ist der finale Wert A_4 = 8/135 als arithmetische Gleichheit.

## D076-C122 (D076)

Aussage: Alternative Darstellung (Aberration bei festgehaltener Uhr): Schreibe einen zukünftigen Nullvektor als K = omega·(1, n) mit omega > 0, |n| = 1; für L sei d_L(n) = [L(1,n)]^0 > 0 und A_L(n) = [L(1,n)]^{Raum}/d_L(n); dann gilt |A_L| = 1 und die Kompositionsidentitäten A_{L_2L_1} = A_{L_2}∘A_{L_1}, d_{L_2L_1}(n) = d_{L_1}(n)·d_{L_2}(A_{L_1}n); sie folgen direkt aus der Homogenität der linearen Transformation.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_aberration_den` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (b x : ℝ), |b| < 1 → |x| ≤ 1 → 0 < 1 - b * x`
  - Begründung: Positivität des Nenners 1−b*x für |b| < 1, |x| ≤ 1 (wohldefinierter kollinearer Fall).
- `CarmenCore.v15_aberration_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (b x : ℝ), 1 - b * x ≠ 0 → 1 - b ^ 2 ≠ 0 → CarmenCore.v15Aberration (-b) (CarmenCore.v15Aberration b x) = x`
  - Begründung: kollineare Umkehrung: v15Aberration (−b) nach v15Aberration b ergibt x (der inverse Boost hat −beta).
- `CarmenCore.v15_aberration_square` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (b x : ℝ), 1 - b * x ≠ 0 → 1 - CarmenCore.v15Aberration b x ^ 2 = (1 - b ^ 2) * (1 - x ^ 2) / (1 - b * x) ^ 2`
  - Begründung: 1 − x'^2 = (1−b^2)(1−x^2)/(1−b*x)^2: der kollineare Kern der Aussage |A_L| = 1.

## D076-C123 (D076)

Aussage: Für den passiven x-Boost gilt d = g(1−beta·n_x), n'_x = (n_x − beta)/(1 − beta·n_x) und n'_perp = n_perp/[g(1−beta·n_x)]; der inverse Boost hat −beta; dies ist die klassische relativistische Aberration; die Möbius-Karte aus V14 tritt damit auch bei der Richtungsabbildung auf.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15Aberration` – **PART** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 68)`
  - Begründung: Lean definiert die Aberrationsformel n'_x = (x-b)/(1-bx) auf dieselbe Weise; die Definition allein trägt nicht die Gesamtaussage mit d- und n'_perp-Formeln.
- `CarmenCore.v15_aberration_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (b x : ℝ), 1 - b * x ≠ 0 → 1 - b ^ 2 ≠ 0 → CarmenCore.v15Aberration (-b) (CarmenCore.v15Aberration b x) = x`
  - Begründung: deckt nur den Teilsatz 'Der inverse Boost hat -beta' (Involutionsformel); die d- und n'_perp-Formeln des Manuskripts fehlen.
- `CarmenCore.v15_aberration_square` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (b x : ℝ), 1 - b * x ≠ 0 → 1 - CarmenCore.v15Aberration b x ^ 2 = (1 - b ^ 2) * (1 - x ^ 2) / (1 - b * x) ^ 2`
  - Begründung: Normbeziehung für die x-Komponente.

## D076-C124 (D076)

Aussage: Für ein Winkelmaß mit Dichte bezüglich des Raumwinkels gilt dOmega' = dOmega/d^2, da partielles n'_x/partielles n_x = (1−beta^2)/(1−beta n_x)^2; folglich transformiert die normierte Zähldichte mit dem Faktor d^2; Energie- oder Intensitätsgewichte benötigen andere, explizit definierte Faktoren.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_aberration_square` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (b x : ℝ), 1 - b * x ≠ 0 → 1 - CarmenCore.v15Aberration b x ^ 2 = (1 - b ^ 2) * (1 - x ^ 2) / (1 - b * x) ^ 2`
  - Begründung: die verwandte Identität 1 − x'^2 = (1−b^2)(1−x^2)/(1−b*x)^2 enthält denselben Faktor (1−b^2)/(1−b*x)^2.

## D076-C126 (D076)

Aussage: Eindeutigkeit der Rapidität: Ersetzt man eta durch eine kontinuierliche Funktion h(eta) und fordert dieselbe Kompositionsregel für dieselben kollinearen Geschwindigkeiten, dann folgt die Cauchy-Gleichung h(eta_1 + eta_2) = h(eta_1) + h(eta_2) (Injektivität der Hyperbelparametrisierung); Stetigkeit liefert h(eta) = a·eta; mit der infinitesimalen Kalibrierung h'(0) = 1 folgt a = 1. Eine Ersetzung eta ↦ beta·I_mu(beta, e) liefert daher im Allgemeinen nicht dieselbe Boostgruppe; V15 hält die gewöhnliche Boostgruppe fest und transportiert Delta I als zusätzliche Zustandsinformation.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.velocity_add_regular` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (u v : ℝ), |u| < 1 → |v| < 1 → 0 < 1 + u * v`
  - Begründung: Positivität des Nenners 1 + u*v der kollinearen Kompositionsregel (Vorarbeit zur Kompositionsstruktur).
- `CarmenCore.velocity_add_opposite` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.PhysicalLimits`)
  - Typ: `∀ (u : ℝ), |u| < 1 → (u + -u) / (1 + u * -u) = 0`
  - Begründung: (u + (−u))/(1 + u*(−u)) = 0: Kompositionsverhalten bei entgegengesetzten Geschwindigkeiten.

## D076-C129 (D076)

Aussage: Für R_0 > 0 wächst die Skalenfolge R_n = R_0·phi^n strikt: R_n < R_{n+1} für alle n; zugleich kehrt die volle Phase nach vier Schritten wieder (dieser Teil ist in D076-C004 erfasst).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.growth_strict_step` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Phase`)
  - Typ: `∀ (R : ℝ), 0 < R → ∀ (n : ℕ), CarmenCore.growth R n < CarmenCore.growth R (n + 1)`
  - Begründung: 0 < R → growth R n < growth R (n+1) ist genau die strikte Wachstumsaussage.

## D076-C132 (D076)

Aussage: Der Koeffizient 1/3 der geraden Reihe wird durch die Volterra-Koeffizientenabbildung a_k ↦ a_k/(2k+1) erzeugt (Integration des Terms beta^2); entsprechend entstehen 1/5, 1/7, … aus den weiteren geraden Potenzen.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_coeff_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (k : ℕ) (a : ℝ), (2 * ↑k + 1) * (a / (2 * ↑k + 1)) = a`
  - Begründung: arithmetisches Fragment (2k+1)·(a/(2k+1)) = a der Koeffizientenabbildung.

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

## D078-C003 (D078)

Aussage: Behauptung: Ein vollständiger Lorentz-Boost ist invertierbar; erst die Projektion auf ausgewählte Observablen kann Informationen verwerfen.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_boost_inverse` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s t x : ℝ),
  g ^ 2 - s ^ 2 = 1 →
    CarmenCore.v15Boost g (-s) (CarmenCore.v15Boost g s t x).1 (CarmenCore.v15Boost g s t x).2 = (t, x)`
  - Begründung: Lean beweist die Invertierbarkeit des algebraischen 1+1-Boosts (v15Boost g s mit g²−s²=1) — Spezialfall der Behauptung über vollständige Lorentz-Boosts.
- `CarmenCore.chart_even_noninjective` – **WEAKER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `¬Function.Injective CarmenCore.chartEven`
  - Begründung: Lean beweist eine Instanz des Informationsverlusts durch Projektion: die gerade Projektion chartEven ist nicht injektiv und verwirft das Vorzeichen — Instanz, nicht der allgemeine Satz.

## D078-C004 (D078)

Aussage: Modellprämisse des idealen Umlaufs: fester Laborumfang L, konstantes β = v/c mit |β| < 1, T0 = L/c; in der Laborkoordinate gelten die Laufzeiten T± = T0/(1∓β).

Status PHYSICAL_POSTULATE, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.plusTime` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 12)`
  - Begründung: Lean definiert plusTime T b = T/(1−b) — die Mitlaufformel T+ = T0/(1−β).
- `CarmenCore.minusTime` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 13)`
  - Begründung: Lean definiert minusTime T b = T/(1+b) — die Gegenlaufformel T− = T0/(1+β).

## D078-C005 (D078)

Aussage: Die normierten geraden und ungeraden Laufzeitanteile G := (T+ + T−)/(2T0) und H := (T+ − T−)/(2T0) betragen im idealen Modell G = 1/(1−β²) und H = β/(1−β²).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.sagnac_sum` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (T b : ℝ), 1 - b ≠ 0 → 1 + b ≠ 0 → CarmenCore.plusTime T b + CarmenCore.minusTime T b = 2 * T / (1 - b ^ 2)`
  - Begründung: sagnac_sum: plusTime T b + minusTime T b = 2·T/(1−b²). Mit plusTime/minusTime als Definitionen von T± und T = T0 ist dies genau (T+ + T−)/(2T0) = 1/(1−β²).
- `CarmenCore.sagnac_difference` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `∀ (T b : ℝ), 1 - b ≠ 0 → 1 + b ≠ 0 → CarmenCore.plusTime T b - CarmenCore.minusTime T b = 2 * T * b / (1 - b ^ 2)`
  - Begründung: sagnac_difference: plusTime T b − minusTime T b = 2·T·b/(1−b²) — genau (T+ − T−)/(2T0) = β/(1−β²).
- `CarmenCore.chartEven` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 12)`
  - Begründung: Lean definiert die Größe G direkt als 1/(1−b²) — derselbe Gegenstand wie die normierte gerade Laufzeitanteilfunktion.
- `CarmenCore.chartOdd` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 13)`
  - Begründung: Lean definiert die Größe H direkt als b/(1−b²) — derselbe Gegenstand wie der normierte ungerade Anteil.

## D078-C006 (D078)

Aussage: Die Potenzreihe von G enthält alle geraden Potenzen von β, die von H alle ungeraden Potenzen, jeweils mit Koeffizient eins (geometrische Entwicklung von 1/(1−β²) bzw. β/(1−β²)).

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chartGeom` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 142)`
  - Begründung: Lean definiert die endliche Teilreihe G_n = Σ_{k<n} b^{2k} (n Terme ab k = 0) — das endliche Gegenstück der behaupteten Reihe von G.
- `CarmenCore.chart_geom_finite_remainder` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ) (n : ℕ), (1 - b ^ 2) * CarmenCore.chartGeom b n = 1 - (b ^ 2) ^ n`
  - Begründung: Lean beweist die endliche Identität (1−b²)·G_n = 1−(b²)ⁿ — Hilfsresultat zur Reihenentwicklung, nicht die Aussage über die volle Reihe.

## D078-C007 (D078)

Aussage: Erste Identität der Umkehrung (eq:v14GH): β = H/G — die Geschwindigkeit ist der Quotient der normierten Anteile.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_reconstruct_beta` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartOdd b / CarmenCore.chartEven b = b`
  - Begründung: chart_reconstruct_beta: chartOdd b / chartEven b = b für |b| < 1 — mit chartOdd = H und chartEven = G genau die Manuskriptidentität β = H/G.

## D078-C008 (D078)

Aussage: Zweite Identität der Umkehrung (eq:v14GH): T± = T0·(G ± H), äquivalent 1/(1∓β) = G ± H.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_directed_plus` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartEven b + CarmenCore.chartOdd b = 1 / (1 - b)`
  - Begründung: chart_directed_plus: chartEven b + chartOdd b = 1/(1−b) für |b| < 1 — genau T+ = T0·(G+H) mit T+/T0 = 1/(1−β).
- `CarmenCore.chart_directed_minus` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartEven b - CarmenCore.chartOdd b = 1 / (1 + b)`
  - Begründung: chart_directed_minus: chartEven b − chartOdd b = 1/(1+b) für |b| < 1 — genau T− = T0·(G−H).

## D078-C009 (D078)

Aussage: Dritte Identität der Umkehrung (eq:v14GH): G² − H² = G (algebraische Konsistenzidentität der normierten Anteile).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_norm_hyperbola` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartEven b ^ 2 - CarmenCore.chartOdd b ^ 2 = CarmenCore.chartEven b`
  - Begründung: chart_norm_hyperbola: chartEven b² − chartOdd b² = chartEven b für |b| < 1 — genau G² − H² = G.

## D078-C012 (D078)

Aussage: Isotrope Reihe (eq:v14I): I(β) = (1/2)·∫_{−1}^{1} dx/(1−βx) = ∫₀¹ dx/(1−β²x²) = Σ_{k≥0} β^{2k}/(2k+1) = artanh β/β für β ≠ 0, mit stetiger Ergänzung I(0) = 1. Die Paarung x,−x liefert die zweite Darstellung; auf |β| ≤ r < 1 konvergiert die geometrische Entwicklung gleichmäßig und absolut, daher ist gliedweise Integration zulässig; die Stammfunktion liefert die geschlossene Form, der stetige Grenzwert folgt aus dem Integral.

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.chartIsotropic` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 207)`
  - Begründung: Lean definiert die geschlossene Form chartIsotropic b = chartEta b / b (Fortsetzung 1 bei b = 0) als Repräsentanten; die Quellnotiz in RapidityChart.lean bezeichnet die Integraläquivalenz ausdrücklich als separate Formalisierungspflicht.
- `CarmenCore.chartEta` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 206)`
  - Begründung: Lean definiert artanh b als (log(1+b) − log(1−b))/2 — die geschlossene Form der letzten Gleichheit.

## D078-C014 (D078)

Aussage: Volterra-Ableitungsformel (zweite Formel von eq:v14volterra): G(β) = d/dβ[β·I(β)]; sie folgt aus der Integralformel mit dem Hauptsatz; daraus G = I + β·I'.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_beta_isotropic_derivative` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → HasDerivAt (fun x => x * CarmenCore.chartIsotropic x) (CarmenCore.chartEven b) b`
  - Begründung: chart_beta_isotropic_derivative: HasDerivAt (fun x => x * chartIsotropic x) (chartEven b) b für |b| < 1 — genau G(b) = d/dβ[β·I(β)] (b) für die Manuskriptobjekte (chartIsotropic = I, chartEven = G als geschlossene Formen).
- `CarmenCore.chartIsotropic` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 207)`
  - Begründung: Lean definiert I als artanh b/b mit Fortsetzung 1 bei 0 — dasselbe Objekt wie die Manuskriptfunktion.
- `CarmenCore.chartEven` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 12)`
  - Begründung: Lean definiert G als 1/(1−b²) — dasselbe Objekt wie der Manuskriptanteil.

## D078-C015 (D078)

Aussage: Die Koeffizienten 1/(2k+1) der I-Reihe (etwa das „kleine Drittel“ 1/3) entstehen allein durch gliedweise Integration der Terme β^{2k} der G-Reihe und müssen nicht zusätzlich angepasst werden; dasselbe gilt für 1/5, 1/7, …

Status PROVEN_ANALYTIC, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_coeff_roundtrip` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (k : ℕ) (a : ℝ), (2 * ↑k + 1) * a / (2 * ↑k + 1) = a`
  - Begründung: Lean beweist die punktweise Koeffizientenalgebra (2k+1)·a/(2k+1) = a — Bestandteil des Koeffizientenmaps, nicht die Integrationsaussage.
- `CarmenCore.chart_coeff_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (k : ℕ) (a : ℝ), (2 * ↑k + 1) * (a / (2 * ↑k + 1)) = a`
  - Begründung: Lean beweist (2k+1)·(a/(2k+1)) = a — die Umkehrrichtung desselben Koeffizientenmaps.

## D078-C017 (D078)

Aussage: Auf geraden analytischen Funktionen ist die Koeffizientenabbildung Σ a_k·b^{2k} ⟷ Σ (a_k/(2k+1))·b^{2k} bijektiv, und der Konvergenzradius bleibt erhalten, da (2k+1)^{1/(2k)} → 1.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_coeff_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (k : ℕ) (a : ℝ), (2 * ↑k + 1) * (a / (2 * ↑k + 1)) = a`
  - Begründung: Lean beweist die punktweise Koeffizientenumkehr (2k+1)·(a/(2k+1)) = a — algebraischer Kern der Bijektion auf Termebene.
- `CarmenCore.chart_coeff_roundtrip` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (k : ℕ) (a : ℝ), (2 * ↑k + 1) * a / (2 * ↑k + 1) = a`
  - Begründung: Lean beweist (2k+1)·a/(2k+1) = a — die Vorwärtsrichtung desselben Maps.

## D078-C019 (D078)

Aussage: Definition der endlichen Abschnitte: I_n := Σ_{k=0}^{n−1} b^{2k}/(2k+1) und G_n := Σ_{k=0}^{n−1} b^{2k} für n ≥ 1 (n zählt Terme ab k = 0).

Status DEFINITION, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NICHT_GEPRUEFT.

- `CarmenCore.chartSeries` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 140)`
  - Begründung: Lean definiert chartSeries b n = Σ_{k ∈ range n} b^(2k)/(2k+1) — dasselbe Objekt auf dieselbe Weise wie I_n.
- `CarmenCore.chartGeom` – **EXACT** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 142)`
  - Begründung: Lean definiert chartGeom b n = Σ_{k ∈ range n} b^(2k) — dasselbe Objekt auf dieselbe Weise wie G_n.

## D078-C021 (D078)

Aussage: Zweite exakte Identität der endlichen Abschnitte: (1−b²)·G_n = 1 − b^{2n}.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_geom_finite_remainder` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ) (n : ℕ), (1 - b ^ 2) * CarmenCore.chartGeom b n = 1 - (b ^ 2) ^ n`
  - Begründung: chart_geom_finite_remainder: (1−b²)·chartGeom b n = 1−(b²)ⁿ — genau die Identität (1−b²)·G_n = 1−b^{2n}.

## D078-C024 (D078)

Aussage: Aus der isotropen Reihe folgt: η = artanh β = β·I(β) und η' = G — die Rapidität ist artanh β, β·I reproduziert sie, und ihre Ableitung ist der gerade Laufzeitanteil.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_beta_isotropic` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), b * CarmenCore.chartIsotropic b = CarmenCore.chartEta b`
  - Begründung: chart_beta_isotropic: b·chartIsotropic b = chartEta b — genau η = β·I(β) für die Manuskriptobjekte (chartIsotropic = I, chartEta = η = artanh).
- `CarmenCore.chart_eta_derivative` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → HasDerivAt CarmenCore.chartEta (CarmenCore.chartEven b) b`
  - Begründung: chart_eta_derivative: HasDerivAt chartEta (chartEven b) b für |b| < 1 — genau η' = G.
- `CarmenCore.chartEta` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 206)`
  - Begründung: Lean definiert η als (log(1+b) − log(1−b))/2 = artanh b.
- `CarmenCore.chartIsotropic` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 207)`
  - Begründung: Lean definiert I als artanh b/b mit Fortsetzung 1 bei 0.

## D078-C025 (D078)

Aussage: Erste Zeile der Cayley-Karte (eq:v14chart): Der positive Laufzeitquotient R = T+/T− hat die Cayley- bzw. Möbiusform R = (1+β)/(1−β), und es gilt R = e^{2η}.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_eta_exp_ratio` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → Real.exp (2 * CarmenCore.chartEta b) = CarmenCore.chartRatio b`
  - Begründung: chart_eta_exp_ratio: exp(2·chartEta b) = chartRatio b für |b| < 1 — genau R = e^{2η}.
- `CarmenCore.chartRatio` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 10)`
  - Begründung: Lean definiert die Cayleyform chartRatio b = (1+b)/(1−b) — derselbe Gegenstand wie R als Funktion von β.
- `CarmenCore.plusTime` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 12)`
  - Begründung: Mit den Definitionen plusTime/minusTime ist der Laufzeitquotient T+/T− genau chartRatio β (Direktdivision der beiden Brüche).
- `CarmenCore.minusTime` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.Sagnac`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 13)`
  - Begründung: siehe plusTime; R = T+/T− = (1+β)/(1−β) ist Direktfolge der beiden Definitionen.

## D078-C026 (D078)

Aussage: Umkehrung der Cayley-Karte (eq:v14chart, erste Gleichheit der zweiten Zeile): β = (R−1)/(R+1).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_inverse_ratio` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartInverse (CarmenCore.chartRatio b) = b`
  - Begründung: chart_inverse_ratio: chartInverse (chartRatio b) = b für |b| < 1; mit chartInverse r = (r−1)/(r+1) genau die Manuskriptformel β = (R−1)/(R+1).
- `CarmenCore.chartInverse` – **DEFINITION_ONLY** (LEAN_OK, NICHT_ANWENDBAR; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `def (Deklaration, kein Theorem; siehe Quelldatei Zeile 11)`
  - Begründung: Lean definiert die Umkehrformel chartInverse r = (r−1)/(r+1) — derselbe Gegenstand.

## D078-C027 (D078)

Aussage: Restliche Umformungen der Karte (eq:v14chart): β = tanh η und η = (1/2)·log R.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_eta_exp_ratio` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → Real.exp (2 * CarmenCore.chartEta b) = CarmenCore.chartRatio b`
  - Begründung: Lean liefert R = e^{2η} als Eingabe der log-Umstellung η = (1/2)·log R; die Umstellung selbst ist kein Lean-Satz.
- `CarmenCore.chart_inverse_ratio` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartInverse (CarmenCore.chartRatio b) = b`
  - Begründung: Lean liefert β = (R−1)/(R+1) als Eingabe der tanh-Umstellung; die tanh-Form selbst ist kein Lean-Satz.

## D078-C028 (D078)

Aussage: Die Cayley-Karte bildet (−1,1) bijektiv auf (0,∞) ab.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_ratio_positive` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → 0 < CarmenCore.chartRatio b`
  - Begründung: Lean beweist chartRatio b > 0 für |b| < 1 — die Abbildung landet in (0,∞).
- `CarmenCore.chart_inverse_sublight` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (r : ℝ), 0 < r → |CarmenCore.chartInverse r| < 1`
  - Begründung: Lean beweist |chartInverse r| < 1 für r > 0 — die Umkehrung landet in (−1,1).
- `CarmenCore.chart_inverse_ratio` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartInverse (CarmenCore.chartRatio b) = b`
  - Begründung: Lean beweist chartInverse ∘ chartRatio = id auf (−1,1) — Injektivitätshalbseite der Bijektion.
- `CarmenCore.chart_ratio_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (r : ℝ), 0 < r → CarmenCore.chartRatio (CarmenCore.chartInverse r) = r`
  - Begründung: Lean beweist chartRatio ∘ chartInverse = id auf (0,∞) — Surjektivitätshalbseite der Bijektion.

## D078-C030 (D078)

Aussage: Im kollinearen relativistischen Vergleichsmodell entspricht der Kartenwechsel dem Addieren von Rapiditäten: η₁₂ = η₁ + η₂, R₁₂ = R₁·R₂ und β₁₂ = (β₁+β₂)/(1+β₁β₂); die dritte Identität folgt durch Einsetzen von R₁·R₂ in die Umkehrformel.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_ratio_composition` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (a b : ℝ),
  |a| < 1 →
    |b| < 1 →
      1 + a * b ≠ 0 →
        1 - (a + b) / (1 + a * b) ≠ 0 →
          CarmenCore.chartRatio ((a + b) / (1 + a * b)) = CarmenCore.chartRatio a * CarmenCore.chartRatio b`
  - Begründung: chart_ratio_composition: chartRatio ((a+b)/(1+a·b)) = chartRatio a · chartRatio b — genau die Kernaussage R₁₂ = R₁·R₂ unter der kollinearen Geschwindigkeitskomposition.
- `CarmenCore.relative_composition` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (a b D E : ℝ),
  D ≠ 0 →
    E ≠ 0 →
      1 + a * b ≠ 0 →
        ∀ (x : ℝ × ℝ),
          CarmenCore.relativeTransfer a D (CarmenCore.relativeTransfer b E x) =
            CarmenCore.relativeTransfer ((a + b) / (1 + a * b)) (D * E / (1 + a * b)) x`
  - Begründung: Lean beweist die Komposition der 1+1-Transfers mit zusammengesetztem Parameter (a+b)/(1+a·b) — das modellseitige Zustandekommen der Kompositionsregel.
- `CarmenCore.v15_boost_comp` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (g s a b t x : ℝ),
  CarmenCore.v15Boost g s (CarmenCore.v15Boost a b t x).1 (CarmenCore.v15Boost a b t x).2 =
    CarmenCore.v15Boost (g * a + s * b) (g * b + s * a) t x`
  - Begründung: Lean beweist die Komposition algebraischer 1+1-Boosts — verwandte Gruppenstruktur, kein Bestandteil der Kartenidentität selbst.

## D078-C031 (D078)

Aussage: Umkehr (Richtungswechsel) bedeutet in der Karte R ↦ R⁻¹ und η ↦ −η, d. h. R(−β) = R(β)⁻¹ und η(−β) = −η(β).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_ratio_reverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartRatio (-b) * CarmenCore.chartRatio b = 1`
  - Begründung: chart_ratio_reverse: chartRatio (−b)·chartRatio b = 1 für |b| < 1 — genau R(−β) = R(β)⁻¹.
- `CarmenCore.chart_eta_reverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), CarmenCore.chartEta (-b) = -CarmenCore.chartEta b`
  - Begründung: chart_eta_reverse: chartEta (−b) = −chartEta b — genau η ↦ −η.

## D078-C033 (D078)

Aussage: I ist gerade (I(−β) = I(β)); I bestimmt daher nicht das Vorzeichen von β.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_isotropic_reverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), CarmenCore.chartIsotropic (-b) = CarmenCore.chartIsotropic b`
  - Begründung: chart_isotropic_reverse: chartIsotropic (−b) = chartIsotropic b — genau die behauptete Geradheit von I.
- `CarmenCore.chart_isotropic_noninjective` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `¬Function.Injective CarmenCore.chartIsotropic`
  - Begründung: chart_isotropic_noninjective: chartIsotropic ist nicht injektiv, Zeugenpaar ±1/2 — zusammen mit der Geradheit genau die Aussage, dass I das Vorzeichen nicht bestimmt („besteimmt nicht das Vorzeichen“ ⟺ Nichtinjektivität bei geradem I).
- `CarmenCore.chart_series_reverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ) (n : ℕ), CarmenCore.chartSeries (-b) n = CarmenCore.chartSeries b n`
  - Begründung: Lean beweist die Geradheit der endlichen Reihe chartSeries (−b) n = chartSeries b n — Hilfsresultat.

## D078-C041 (D078)

Aussage: I_rel ist invariant unter gemeinsamen Lorentztransformationen: (ΛU)·(ΛV) = U·V, also bleibt I_rel unverändert; eine Transformation nur eines der beiden Vektoren ändert im Allgemeinen Γ.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_pair_invariant` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b D : ℝ),
  D ≠ 0 →
    D ^ 2 = 1 - b ^ 2 →
      ∀ (u v : ℝ × ℝ),
        CarmenCore.chartMinkowski (CarmenCore.relativeTransfer b D u) (CarmenCore.relativeTransfer b D v) =
          CarmenCore.chartMinkowski u v`
  - Begründung: Lean beweist die Invarianz der 1+1-Kontraktion chartMinkowski unter relativeTransfer mit D² = 1−β² — algebraisches Analogon in einer Ebene, nicht die vierdimensionale Aussage.

## D078-C043 (D078)

Aussage: Die Richtungsintegration in eq:v14I ist im Ruhesystem eines ausgezeichneten Beobachters definiert; gleichmäßige Koordinatenwinkel eines beliebig geboosteten Rahmens sind wegen Aberration im Allgemeinen nicht mehr gleichmäßig.

Status PHYSICAL_POSTULATE, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.v15_aberration_square` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.MomentTransport`)
  - Typ: `∀ (b x : ℝ), 1 - b * x ≠ 0 → 1 - CarmenCore.v15Aberration b x ^ 2 = (1 - b ^ 2) * (1 - x ^ 2) / (1 - b * x) ^ 2`
  - Begründung: Lean beweist die Verzerrungsformel 1 − v15Aberration(b,x)² = (1−b²)(1−x²)/(1−b·x)² der 1+1-Aberration — Beleg, dass die Winkeltransformation nicht maßstreu ist; kein Beweis der Behauptung über Kugelverteilungen.

## D078-C048 (D078)

Aussage: Rohrekonstruktion (eq:v14raw): Für positive Daten p = τ₊, m = τ₋ mit h = D·T0 im idealen Modell p = h/(1−β), m = h/(1+β) folgt durch Addition der Kehrwerte und Bildung des Differenzenquotienten: β = (p−m)/(p+m), h = 2·p·m/(p+m), D = h/T0.

Status PROVEN_ANALYTIC, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_measured_inverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (p m : ℝ), 0 < p → 0 < m → CarmenCore.chartInverse (p / m) = (p - m) / (p + m)`
  - Begründung: chart_measured_inverse: chartInverse (p/m) = (p−m)/(p+m) für p, m > 0; mit β = chartInverse(R) und R = p/m genau die Manuskriptformel β = (p−m)/(p+m).
- `CarmenCore.clock_pair_inverse` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ),
  T ≠ 0 →
    D ≠ 0 →
      1 - β ≠ 0 →
        1 + β ≠ 0 →
          2 * CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D /
              (T * (CarmenCore.clockPlus T β D + CarmenCore.clockMinus T β D)) =
            D`
  - Begründung: clock_pair_inverse: 2·clockPlus·clockMinus/(T·(clockPlus + clockMinus)) = D; mit p = clockPlus T0 β D, m = clockMinus T0 β D, T = T0 genau h = 2pm/(p+m) = D·T0.

## D078-C049 (D078)

Aussage: Umkehrung und Bijektivität: 1−β = 2m/(p+m) und 1+β = 2p/(p+m); daher reproduzieren die inversen Formeln exakt p, m; die Karte (p,m) ⟷ (β,h) ist bijektiv zwischen (0,∞)² und (−1,1)×(0,∞).

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.chart_reconstruct_common_scale` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (p m : ℝ),
  0 < p → 0 < m → 2 * p * m / (p + m) / (1 - (p - m) / (p + m)) = p ∧ 2 * p * m / (p + m) / (1 + (p - m) / (p + m)) = m`
  - Begründung: chart_reconstruct_common_scale: (2pm/(p+m))/(1−(p−m)/(p+m)) = p und (2pm/(p+m))/(1+(p−m)/(p+m)) = m für p, m > 0 — genau die exakte Reproduktion von p und m aus (β, h).
- `CarmenCore.chart_inverse_sublight` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (r : ℝ), 0 < r → |CarmenCore.chartInverse r| < 1`
  - Begründung: Lean beweist |chartInverse r| < 1 für r > 0 — die Wertebereichshälfte der Bijektivitätsbehauptung.

## D078-C051 (D078)

Aussage: Nulltest: Das Produkt pm/T0² = D²·G ist der bekannte SR-Nulltest; es ist eins, wenn D = 1/√G. Es gilt nur im angenommenen idealen Ringmodell mit konstanter Uhrenrate; das Messpaar erzeugt daher nicht schon allein eine Lorentz-Uhrenrate.

Status OPEN, Abdeckung FULLY_FORMALIZED, Verifikation LEAN_OK, Nanoda NANODA_OK.

- `CarmenCore.clock_pair_product` – **EXACT** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ),
  1 - β ≠ 0 → 1 + β ≠ 0 → CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D = D ^ 2 * T ^ 2 / (1 - β ^ 2)`
  - Begründung: clock_pair_product: clockPlus T β D·clockMinus T β D = D²·T²/(1−β²); mit p, m, T0 genau pm = D²·T0²·G, d. h. pm/T0² = D²G.
- `CarmenCore.clock_pair_nulltest_iff` – **STRONGER** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `∀ (T β D : ℝ), T ≠ 0 → |β| < 1 → (CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D = T ^ 2 ↔ D ^ 2 = 1 - β ^ 2)`
  - Begründung: clock_pair_nulltest_iff: clockPlus·clockMinus = T² ⟺ D² = 1−β² für T ≠ 0, |β| < 1 — beweist mehr als das Manuskript (Hin- und Rückrichtung des Nulltests statt nur „eins, wenn D = 1/√G“).
- `CarmenCore.nonrelativistic_clock_counterexample` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RelativePhase`)
  - Typ: `CarmenCore.clockPlus 1 (3 / 5) 1 * CarmenCore.clockMinus 1 (3 / 5) 1 ≠ 1`
  - Begründung: Lean führt ein Instanzbeispiel (β = 3/5, D = 1), in dem der Nulltest ohne Lorentzrate scheitert — stützt den Ausschlussteil, ist aber nur eine Instanz.

## D078-C052 (D078)

Aussage: Die normierte Darstellung kann mit η oder R anstelle von β verlustfrei gespeichert werden, sofern h erhalten bleibt.

Status OPEN, Abdeckung PARTIALLY_FORMALIZED, Verifikation TEIL_LEAN_OK, Nanoda TEIL_NANODA_OK.

- `CarmenCore.chart_ratio_inverse` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (r : ℝ), 0 < r → CarmenCore.chartRatio (CarmenCore.chartInverse r) = r`
  - Begründung: Lean beweist chartRatio ∘ chartInverse = id auf (0,∞) — Baustein der Verlustfreiheit der R-Speicherung.
- `CarmenCore.chart_inverse_ratio` – **PART** (LEAN_OK, NANODA_OK; Modul `SSZ-Core/CarmenCore.RapidityChart`)
  - Typ: `∀ (b : ℝ), |b| < 1 → CarmenCore.chartInverse (CarmenCore.chartRatio b) = b`
  - Begründung: Lean beweist chartInverse ∘ chartRatio = id auf (−1,1) — die andere Richtung; die η-Speicherung (Injektivität von chartEta) ist in Lean nicht als Satz geführt.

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


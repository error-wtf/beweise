# V7 – Fünf Tetraeder und Orientierungsmittelung

9. Dezember 2026. Fortsetzung der Forschungsdiskussion über Carmens
Winkelmomente. Mathematisches Referenzmodell; keine fundamentale Herleitung
der SSZ, keine experimentell bestätigte Vorhersage.

## 1. Exakte Konstruktion (SSZ-GEO-006)

Setze φ=(1+√5)/2, a=φ−1=1/φ und b=φ. Dann gelten ab=1,
b−a=1, a²+b²=3, a⁴+b⁴=7 und a⁶+b⁶=18.

Die 20 unnormierten Richtungen sind die acht Vorzeichenkombinationen
(±1,±1,±1) und die zwölf Richtungen
(0,±a,±b), (±b,0,±a), (±a,±b,0).
Alle werden durch √3 geteilt. Die Indizes 0–19 sind in
`reference/orientation_coordinates_v7.json` exakt angegeben.

Eine disjunkte Zerlegung in reguläre Tetraeder ist:
- (0,3,5,6)
- (1,8,13,18)
- (2,10,12,17)
- (4,9,11,19)
- (7,14,15,16).

Beweis: Jede rohe Norm zum Quadrat ist 3, jedes paarweise Skalarprodukt
innerhalb eines Tetraeders −1; die fünf Indexmengen bilden eine Partition.
Die Identitäten folgen direkt aus ab=1, b−a=1 und a²+b²=3. Das Skript
prüft alle 20 Normen, 30 Paarprodukte und die Partition exakt im
quadratischen Zahlenkörper. Jede der fünf Konfigurationen hat
verschwindendes erstes und isotropes zweites Moment. Die Konstruktion
ist eine der möglichen Orientierungsmittelungen, keine Minimalitätsaussage
über die Anzahl der Konfigurationen.

## 2. Isotropie bis Grad fünf (SSZ-GEO-007)

Für e=(x,y,z) ist M_k(e)=1/20 Σ_j (e·v_j/√3)^k.
Die Gesamtmenge ist antipodal, also verschwinden alle ungeraden Momente.
Der Rohmoment P_k=3^(k/2) M_k erfüllt exakt
P_0=1, P_2=x²+y²+z², P_4=9(x²+y²+z²)²/5.
Für P_4 ergibt die Ausmultiplizierung
[(2+a⁴+b⁴)(x⁴+y⁴+z⁴)+(12+6a²b²)(x²y²+y²z²+z²x²)]/5.
Damit M_2=|e|²/3, M_4=|e|⁴/5. Diese Werte entsprechen der gleichmäßigen
Kugelverteilung für jede Richtung. Durch Koeffizientenvergleich der
homogenen Polynome folgen sämtliche gemischten Monom-Momente bis Grad 5.
Die Dodekaeder-Eckpunkte liefern somit eine sphärische 5-Design-Quadratur.
Es wird keine Originalität dieser bekannten geometrischen Konstruktion
beansprucht.

## 3. Vollständiges sechstes Moment (SSZ-GEO-008)

P_6 = 4(x⁶+y⁶+z⁶)
    + (6+3a²)(x⁴y²+y⁴z²+z⁴x²)
    + (6+3b²)(x²y⁴+y²z⁴+z²x⁴)
    + 36x²y²z².
M_6=P_6/27. Die kontinuierliche Kugel liefert |e|⁶/7.
Entlang e=(1,0,0) gilt M_6=4/27 und Differenz 1/189.
Dieser Unterschied ist richtungsabhängig, nicht generell positiv.

## 4. Geometrische Projektionsreihe

Für |β|<1 und |e|=1 ist F(β,e)=Σ 1/(1−β e·n_j)/20,
mit absolut konvergenter geometrischer Reihenentwicklung.
Entlang der x-Achse, t=β², gilt exakt

F_5(β) = [2/(1−t/3)+1+(2−t)/(1−t+t²/9)]/5.

Die isotrope Kugel liefert atanh(β)/β, mit stetigem Wert 1 bei β=0.
Folglich F_5−F_iso=β⁶/189+O(β⁸) entlang der Achse.
Für den einzelnen Tetraeder entlang x ist F=1/(1−t/3).
Diese Reihe ist nicht die allgemeine physikalische Lichtinterzeptionszeit;
die Unterscheidung aus V6 bleibt bestehen. Für die tatsächliche
Lichtinterzeption ist das ungerade Stück exakt β μ/(1−β²), dessen Mittel
schon bei jedem einzelnen Tetraeder verschwindet. Die geraden Terme
werden durch die jeweils einschlägigen Winkelmomente bestimmt.

## 5. Orientierungsmittelung als mathematischer Mechanismus (SSZ-DYN-001)

Vier Richtungen pro Konfiguration, fünf gleich gewichtete Konfigurationen:
der volle Mittelwert ist exakt der 20-Richtungs-Mittelwert. Eine vorgegebene
periodische Folge 0,1,2,3,4,0,... mit gleicher Verweilzeit realisiert diesen
Mittelwert nach jedem vollständigen Zyklus.

Für eine beschränkte beobachtbare Größe A_i, |A_i|≤1, setze
μ=(Σ A_i)/5 und N=5q+r, 0≤r≤4. Dann
|Σ_{j<N} A_{j mod 5}/N−μ|≤2r/N≤8/N.
Beweis: Die q vollen Zyklen löschen sich exakt; jeder der r Restterme
A_i−μ hat Betrag höchstens 2. Dies ist eine deterministische endliche
Zeitabschätzung, keine Behauptung über eine natürliche Dynamik.

Eine gleichmäßige Haar-Mittelung über SO(3) liefert für jede feste
Einheitsrichtung die gleichmäßige Kugelverteilung und somit alle Momente.
Die endliche periodische Konstruktion erreicht nur die angegebene
Quadraturordnung. Eine physikalische Ableitung der Orientierungsbewegung,
Verweilzeiten, effektiven Feldgleichungen, Lorentzinvarianz und des
Anschlusses an das Materiefunktional bleibt offen. Ein vorgeschriebener
Zyklus ist keine aus SSZ abgeleitete mikroskopische Bewegung.

## 6. Formale Zuordnung

`lean/SSZOrientationAverage.lean` enthält 21 neue algebraische
Theorem-Entwürfe: goldene Identitäten, rohe Momente 0–6, normalisierte
Momente, fünf explizite Tetraeder-Zertifikate (unter den goldenen
Identitäten), Mittelwert- und Restabschätzung. Die vollständige
Kugelmaß-/Haar-Formalisierung und das dynamische Modell sind nicht
enthalten. `reference/checks_v7.py` prüft die konkreten Konstruktionen
unabhängig von Lean symbolisch und mit exakter rationaler Arithmetik.

Alle ursprünglichen acht analytischen Zieldefinitionen und ihr Gate
bleiben unverändert. FinitePlateauTarget, kritischer Endpunkttyp und
stationäre Zweige bleiben formal offen. Keine neuen Aussagen über die
physikalische Gültigkeit von SSZ. Kein Kernel- oder Nanoda-Zertifikat.

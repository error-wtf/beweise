# B13 · Welche Paare können den großen Rest tragen?

Carmen Casu und Lino Casu · [B11](../rh-green-v11-b11/README.md) · [B12](../rh-green-v11-b12/README.md) · [Lean](VaughanLocalization.lean) · [Typen](lean.txt) · [Nanoda](nanoda.txt)

**Ergebnis.** Für das logarithmische Fenster aus B11 lassen sich beide kurzen Randstreifen der gerichteten Vaughan-Summe und sämtliche rationalen Richtungen bis zur Höhe Q mit gemeinsamem Fehler O((1+Q)/√X) entfernen. Dabei ist der kurze Faktor höchstens X^(1/3). Der Beweis verwendet keine Nullstellenannahme. Die Abschätzung der übrigen Paare bleibt offen.

## 1 · Vom Fenster zur Doppelsumme

Seien R=5/4, X>R, a=log(R)/4 und φ die Faltung von vier Kopien von 1_[0,a]. Setze W(v)=φ′(log v) für v>0 und sonst null. Definiere

    T(X) = Σ_{n≥1} μ(n) W(n/X)/n,   H=⌊√(RX)⌋,
    K(h) = Σ_{m≥1} W(mh)/m,       A(d,e)=μ(d)μ(e) K(de/X)/(de).

Die [bestehende Reduktion](../../forschung/riemann/ptatg/MoebiusProducerReduction.lean) ergibt T(X)=−Σ_{d,e≤H} A(d,e). In der Faltungsidentität μ=2b−b∗b∗1+(μ−b)∗(μ−b)∗1 mit b=μ auf [1,H] und null sonst verschwindet 2b auf dem Fenster. Der letzte Term beginnt erst bei (H+1)²>RX. Die Doppelsumme behält die Möbius-Vorzeichen. K(h) endet spätestens bei ⌊R/h⌋, entsprechend dem [Erratum](../../forschung/riemann/ptatg/MoebiusProducerReductionErratum.lean). Es wird keine Prime-zu-Integral-Näherung benötigt.

## 2 · Kubische Auslöschung in der inneren Summe

Setze g(v)=W(v)/v für v>0 und sonst null. Dann ist K(h)=hΣ_{m∈ℤ}g(mh) und ∫g=φ(4a)−φ(0)=0. Für t∈ℝ gilt durch vierfache Faltung bzw. fortgesetzte Integration von Stufenfunktionen

    φ(t) = Σ_{j=0}^4 (−1)^j binom(4,j) (t−ja)₊³/6.

Hier ist g kompakt getragen und C¹. Die stückweise glatte zweite Ableitung hat beschränkte Variation. An den fünf Knoten v=exp(ja) springt g″ um (−1)^j binom(4,j)/v³. Das folgt direkt aus

    g″(v)=(φ‴−3φ″+2φ′)(log v)/v³.

Die Sprünge tragen höchstens 16 bei. Zwischen den Knoten ist φ‴ der Reihe nach 1, −3, 3, −1. Aus der Summenformel und 4a=log(5/4)<1/4 folgen |φ″|≤4 und |φ′|≤1/2. Somit gilt im Inneren der glatten Stücke

    |g‴(v)| = |(−6φ‴+11φ″−6φ′)(log v)|/v⁴ ≤ 65,
    Var(g″) ≤ 16 + 65/4 = 129/4.

Die rechte Version von g″ legt das Stieltjes-Maß fest. Für u∈[0,1] setze B₁=u−1/2, B₂=u²−u+1/6 und B₃=u(u−1/2)(u−1). Einmalige partielle Integration jeder Gitterzelle ergibt die Trapezdifferenz h∫B₁({v/h})g′(v)dv. Die beiden nächsten Integrationen benutzen B₂′=2B₁ und B₃′=3B₂. Die periodischen Fortsetzungen von B₂ und B₃ sind stetig. Alle äußeren Randterme verschwinden. Bei der letzten Integration müssen die Sprünge von g″ mitgeführt werden. Es folgt exakt

    K(h) = −h²/2 ∫ B₂({v/h})g″(v)dv
         =  h³/6 ∫ B₃({v/h}) dg″(v).

Wegen u(1−u)≤1/4 und |u−1/2|≤1/2 erhält man für jedes h>0

    |K(h)| ≤ 129 h³ / 192 < h³.

Dies ist Auslöschung vor der Betragsbildung. Eine separate Summe der Absolutwerte von W hätte den verschwindenden Integralterm verloren. Die Rechnung betrifft das glatte Log-Fenster und ist nicht auf das stückweise konstante Zweifenster übertragbar.

## 3 · Kurze Faktoren und rationale Richtungen

Jetzt ist |A(d,e)|≤d²e²/X³. Jedes Teilgebiet eines Rechtecks [1,U]×[1,V] kostet höchstens (UV/X)³. Streiche nacheinander d≤D und e≤D mit D=⌊X^(1/3)⌋. Der zweite Streifen enthält nur noch d>D. Beide zusammen kosten höchstens 2(DH/X)³≤2R^(3/2)/√X.

Eine zusätzliche Menge von höchstens kH Paaren kostet höchstens kH⁵/X³≤kR^(5/2)/√X. Dazu gehört zum Beispiel das Band |d−e|≤J mit k=2J+1. Für die rationale Richtung schreibe d/e in gekürzter Form. Ihre Höhe ist max(d,e)/ggT(d,e). Für jede Höhe v≤Q gibt es auf einer Seite der Diagonale höchstens v mögliche Zähler und ⌊H/v⌋ Vielfache pro Zähler. Die Vereinigung beider Seiten umfasst höchstens 2QH Paare. Doppelte Parametrisierungen werden in der Menge nur einmal gezählt.

Sei B die Summe von A über d,e>D mit d,e≤H und Richtungshöhe >Q. Damit gilt

    |T(X)+B| ≤ (2R^(3/2)+2Q R^(5/2))/√X.

Für Q=⌊X^ε⌋ erreichen alle entfernten Beiträge zusammen die gewünschte Skala. Um T nach unten zu begrenzen, fehlt eine **obere** Schranke für Re B. Die Anzahl der verbleibenden Paare kann weiterhin von Ordnung X sein. Der absolute Einzeltermansatz liefert dort nur O(1). Ein Gegenbeispiel zur RH oder ein RH-Beweis folgt daraus nicht.

## 4 · Prüfumfang

Die [19 Theoreme und sechs Definitionen](CheckB13.lean) verwenden die echte Producer-Identität und prüfen die Möbius-Norm, Rechtecke, Teilmengen, Vorzeichen, Zählung und Potenzrechnung. Der Satz slope_localization hat die kubische Kernschranke als explizite Voraussetzung. Für §2 sind die Bernoulli-Schranke, die punktweise Abschätzung und die abschließende Konstantenrechnung formalisiert. Die Ableitungs- und Stieltjes-Rechnung selbst ist ein analytischer Beweis auf Papier. Es liegt keine externe Begutachtung vor.

Mit Lean 4.35.0-rc4, dem Mathlib-Stand aus B12, leanexport, nanoda_bin, leanchecker und python-flint 0.9.0 führt `bash verify.sh` den isolierten Test aus. LEAN_PATH muss die gepinnten Bibliotheken enthalten. Der Test verwendet 192 Bit, exakte ganzzahlige Fenstergrenzen, X aus {100,400,1024,10000} und Q aus {0,1,3}. Er prüft die 4.273 unterschiedlichen Kernargumente innerhalb dieser vier Läufe, die Gleichheit bis auf ein Null enthaltendes Intervall mit Betrag unter 10⁻⁴⁰ und die zwölf Restschranken. Die Anzahl zählt pro Lauf, ohne laufübergreifende Deduplizierung.

| ID | Status | Priorität | Evidenz | Befund und Maßnahme |
|---|---|---|---|---|
| P01 | PASS | P1 | L1 | Exponent 1/3 aus D³≤X, kein Fit |
| P02 | PASS | P0 | L1 | Endliche Faltung, keine Annahme über Nullstellen |
| P03 | PASS | P1 | L1 | Integral verschwindet vor Betragsbildung |
| P04 | PASS | P1 | L1 | INPUTS.sha256 vor isoliertem Replay |
| P05 | JUDGMENT | P2 | L0 | Keine empirische Vorhersage |
| P06 | PASS | P1 | L1 | Kurze und dünne Mengen explizit abgegrenzt |
| P07 | PARTIAL | P1 | L1 | Transitive Axiome und Nanoda, Stieltjes-Transfer offen |
| P08 | PASS | P0 | L1 | Direkte Summe und bilineare Summe separat berechnet, Erratum berücksichtigt |

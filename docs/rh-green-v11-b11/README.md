# B11 · Deterministische Möbius-Zerlegung

Carmen Casu und Lino Casu · [Gemeinsame analytische Herleitung mit B12](../rh-green-v11-b12/README.md) · [Lean-Quelle](DeterministicPrimeSplit.lean) · [Typen und Axiome](lean.txt) · [Nanoda](nanoda.txt)

**Genaue Aussage.** Für ein beliebiges komplexwertiges Fenster W, X,R>0, N=⌊RX⌋ und y=√(RX) zerlegt `largest_prime_factor_split` die endliche Möbius-Summe bei N. Der kleine Sektor enthält die Zahlen mit allen Primfaktoren ≤y. Die übrigen Terme sind die negative Summe über Primzahlen y<p≤N der mit 1/p gewichteten Möbius-Summe bei X/p und Grenze ⌊RX/p⌋. Denn ein zweiter großer Faktor, auch derselbe, würde das Produkt über N heben. Die Gleichheit am Schnitt gehört zum kleinen Sektor. Für W mit Träger [1,R] sind alle weggelassenen Summanden null.

**Rekursion.** Der Sprung von p−1 zu p beträgt −S(⌊B/p⌋,X/p,p−1)/p. Der veränderte Index B/p ist wesentlich. Bei der separaten Euler-Faktorisierung begrenzt B den teilerfremden Rest b, nicht das Produkt ab. Der Primzahlsatz ist ein klassischer Satz. Die unbedingte Potenzschranke für diese gekoppelte Summe bleibt offen.

**Weitere Typen.** Die Taylorrechnung ist eine Polynomidentität. Der Satz zur Dominanz prüft Vorzeichen und einen Grenzwert. Das Fensterintegral setzt eine Mertens-Schranke voraus. Der endliche Phasentest beweist lokale Identitäten und die Nichtverschwindung eines endlichen Produkts. Für die asymptotischen Übergänge gilt die analytische Darstellung in B12, einschließlich des dortigen Gegenbeispiels mit wachsender Primzahlmenge.

Der unveröffentlichte Arbeitsentwurf zu B11 wurde in einer Kopie repariert. Unter anderem wurden Teilbarkeitszeugen, Indexsubstitution, reelle und komplexe Einbettung sowie die negative Potenz im Grenzwert korrigiert. Die 17 Theoremtypen und vier Definitionen bleiben erhalten. Die ursprüngliche Übersicht wurde auf den tatsächlich geprüften Inhalt begrenzt. Die acht Module im Verzeichnis B12 werden davon unabhängig gebaut.

## Reproduktion und interne Prüfung

Mit Lean 4.35.0-rc4, Mathlib 2da3ab0a20dc0c66f56a557e37df39f7d36cb953 im LEAN_PATH und den gepinnten Werkzeugen leanchecker, leanexport, nanoda_bin im PATH hier `bash verify.sh` ausführen. Die Axiomkontrolle umfasst 75 Konstanten inklusive Hilfsnamen, die exportierten Theoreme werden einzeln nach Namen abgeglichen. Der Python-Test liefert rationale Beispiele und kein asymptotisches Zertifikat.

| ID | Status | Priorität | Evidenz | Befund und Maßnahme |
|---|---|---|---|---|
| P01 | PASS | P1 | L1 | y durch Produktgrenze bestimmt, kein Fit |
| P02 | PASS | P0 | L1 | Zerlegung ohne Nullstellenannahme, Mertens-Hypothese separat |
| P03 | PASS | P1 | L1 | Operatorprodukt und Rekursion mit getrennten Grenzen |
| P04 | PASS | P1 | L1 | INPUTS.sha256 vor frischem Replay fixiert |
| P05 | JUDGMENT | P2 | L0 | Testfenster nur für algebraische Regression |
| P06 | PASS | P1 | L1 | Endliche Identitäten von Grenzübergängen getrennt |
| P07 | PARTIAL | P1 | L1 | Lean und Nanoda, externe Fachbegutachtung offen |
| P08 | PASS | P0 | L1 | Gegenphasen und Ursprung getrennt, B12 §7 |

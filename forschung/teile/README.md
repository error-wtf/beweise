# Geometrie und Detektion bei vier Phasen

Diese drei Teilmodule ergänzen die Phasenmodelle V17 und V18. Die Nummern D016 und D069 beziehen sich auf die Manuskripteinheiten. Die Aussagen betreffen endliche Vektoren und explizite Signalmodelle. Sie liefern keine empirische Identifikation eines physikalischen Mechanismus.

## V17 · Geometrie

[Grundlagen](D016_V17/Grundlagen.lean) betrachtet gleichverteilte Punkte auf vier Zuständen. Für die Indikatoren Xᵢ gilt E Xᵢ = 1/4 und E(XᵢXⱼ) = δᵢⱼ/4. Die zentrierten Variablen Yᵢ=Xᵢ−1/4 haben Kovarianz Cᵢⱼ=δᵢⱼ/4−1/16. Die Diagonale ist 3/16. Normierung ergibt G=(4I−J)/3, wobei J die Einsmatrix bezeichnet. G verschwindet auf den konstanten Vektoren und wirkt auf der dreidimensionalen Ebene mit Koordinatensumme null als 4/3 mal die Identität. Die vier expliziten Einheitsvektoren in ℝ³ haben die Gram-Matrix G. Das zeigt die Simplexgeometrie ohne eine physikalische Rauminterpretation vorauszusetzen.

Der Entwurf referenzierte D016_C008 ohne Deklaration. Die neue Deklaration fasst Normierung und Einträge zusammen. Zusätzlich wurden die Summenumformungen, die Normierung mit der Quadratwurzel und die endliche Gram-Prüfung repariert.

## V18 · Alternanz und Gegenbeispiel

[Grundlagen](D069_V18/Grundlagen.lean) und [Detektor](D069_V18/Detektor.lean) verwenden den alternierenden Koeffizienten c(y)=(y₀−y₁+y₂−y₃)/4. Der zyklische Shift ändert das Vorzeichen von c. Die Beweise zu Shift, Bildmengen und zweiter Harmonischer wurden korrigiert. Bei D069-C007 ist die Größe der Gram-Matrix entscheidend. Die Spaltenlesart wird getrennt von der widerlegten Zeilenlesart behandelt.

**Korrektur des lokalen Beweisentwurfs zu D069-C021.** Die ursprüngliche dritte Konjunktion verlangte c(f³)≠0 für f=(1,0,−1,0). Punktweise gilt f³=f und daher c(f³)=0. Die exakte Negation der ursprünglichen Konjunktion steht in D069_C021_widerlegt. Als neues Beispiel dient y=1+f=(2,1,0,1). Es gilt c(y)=0 und y³=(8,1,0,1), also c(y³)=3/2. Dies ist D069_C021_korrigiert. Der Gleichanteil verändert bei nichtlinearer Verstärkung das Ergebnis. Der ursprüngliche Anspruch für f bleibt widerlegt.

## Herkunft

Arbeitsentwürfe vom 11. Dezember 2026 unter forschung/teile, lokal separat erhalten. Die Prüfsummen der Ausgangsdateien folgen unten. Für die hier veröffentlichten Fassungen gelten die Quellhashes in der [Replay-Quittung](../belege/quittung.json) und das Archivmanifest.

```text
4991e0c13430dc438fa91742c7ea226cf98527a463c12f0f84ebbf59402f4ebf  D016_V17/Grundlagen.lean
fd8c05f0498895c68baa6cfa6b401b7bdc996645b811b947051abb89084c4339  D069_V18/Detektor.lean
d5d8b70c03cac3adb19306391c86d449502d7451486495a79675fbd6afec68ef  D069_V18/Grundlagen.lean
```

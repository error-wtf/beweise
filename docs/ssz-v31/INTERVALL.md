# 2 · Energieintervall

## Untere Grenze für jedes Radialfeld

[radial_lower](V31Lower.lean) gilt für jedes Feld der Klasse Radial und alle positiven G und ℓ. Der Zwischenwertsatz liefert einen Radius R mit Z(R)=exp(−1/2). Die [radiale Morrey-Schranke](V31Morrey.lean) impliziert für die innere quartische Energie

    W₄ innen ≥ 8ℓ²/(27GR exp(2)).

Für den äußeren Anteil verwende die Nichtnegativität von (rZ′/Z−b/r)². Auf [R,t] ist log Z absolut stetig, weil Z dort nach unten beschränkt ist. Integration, t→∞ und die Wahl b=R/2 ergeben ∫ ab R von r²(Z′/Z)² ≥ R/4. Folglich

    W[Z] ≥ R/(2G) + 8ℓ²/(27GR exp(2))
         ≥ (ℓ/G) 4/(3√3 exp(1)).

Die letzte Ungleichung folgt durch quadratische Ergänzung. Das ist eine Feldschranke. Die Übertragung auf die in M1 bewiesene universelle Konstante benötigt noch die Brücke zur radialen Kapazität.

## Obere Vergleichsrechnung

Wähle y=−b+a log(r/R) innen und y=−bR/r außen mit a=2/3 und b=1/2. Das Profil ist stetig bei R. Die Ableitungen dürfen dort springen. Bei null ist der Logarithmus mit Gewicht r² in L⁶, im Unendlichen fällt y wie 1/r. Einsetzen liefert

    W₂ = (25/36) R/(2G),
    W₄ = ℓ²/(2GR) [16/(27 exp(1)) + (1/16) ∫₀¹ t⁴ exp(−t) dt].

Der Innenfaktor stammt aus [V29](../ssz-v29/V29Power.lean). Außen ist t=R/r. Die Stammfunktion −(t⁴+4t³+12t²+24t+24)exp(−t) ergibt das exakte Integral 24−65/exp(1). [V31Bounds](V31Bounds.lean) beweist diese Auswertung, die Positivität des resultierenden Faktors B und die strikte Verbesserung gegenüber der Ersetzung des Integrals durch 1/5.

Mit A=25/36, B=16/(27 exp(1))+(24−65/exp(1))/16 und R=ℓ√(B/A) folgt für den Vergleich der Faktor √(AB). Die vollständige Einbettung des stückweisen Feldes und die Kapazitätsgleichheit sind analytische Schritte.

| Dimensionsloser Faktor | Näherung |
|---|---:|
| Untergrenze der Radialklasse | 0,283193726 |
| Oberer Vergleich mit 1/5 | 0,400089080 |
| Oberer Vergleich mit exaktem Integral | 0,393958192 |

Die gerundeten Werte sind numerische Orientierung. Die Lean-Aussagen verwenden die exakten Ausdrücke. Keine Messdaten oder Anpassung von Parametern gehen in die Wahl des Vergleichsfeldes ein.

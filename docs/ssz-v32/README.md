# V32 · Was die Materiegewichte über die Metrik aussagen

Forschungsansatz von Carmen Casu und Lino Casu. KI-gestützte Herleitung und Formalisierung. Ausgangsstand 68d4ba6. [Prüfung und Grenzen](../ssz-v33/REVIEW.md).

## Bedingte Rekonstruktion

Wir setzen statische Koordinaten ohne Shift, positive Lapse N, eine positiv definite räumliche Metrik h und ein minimal gekoppeltes komplexes Skalarfeld voraus. In drei Raumdimensionen ergeben sich aus dem Volumenfaktor N√det h und der inversen Metrik die Koeffizienten von Zeit-, Raum- und Potentialterm. Bei gleicher Feldnormierung, gleichem Potential und punktweisem Koeffizientenvergleich mit den M1-Gewichten schreiben wir D=exp(y), V=√det h.

    V/N = D⁻⁴,     NV hⁱʲ = δⁱʲ,     NV = D⁻².

Division ergibt N²=D². Positivität wählt N=D. Die zweite Gleichung liefert hⁱʲ=D²δⁱʲ und daher hᵢⱼ=D⁻²δᵢⱼ. Die Determinante ergibt V=D⁻³ und erfüllt die erste Gleichung. Die Zuordnung setzt die Kopplung voraus. Eine Variation der Metrik oder eine Auswahl unter anderen Materiekopplungen folgt daraus nicht.

## Zwei verschiedene schwache Felder

Setze c=1, m=GM und w=m/ρ. In der arealen Portalmetrik gilt A=(1+m/r)⁻² und B=1/A. Der Wechsel dρ/ρ=√B dr/r integriert sich mit Normierung im Unendlichen zu ρ=r exp(−m/r). Somit w=u exp(u) für u=m/r, also u=w−w²+O(w³). Es folgen A=1−2w+5w²+O(w³) und (r/ρ)²=1+2w+O(w²).

Für die isotrope M1-Kopplung ist die [V31-Fernfeldannahme](../ssz-v31/FERNFELD.md) y=−w+O(w⁵) mit der entsprechenden Massenidentifikation erforderlich. Dann gilt A=exp(2y)=1−2w+2w²+O(w³), hᵢⱼ=(1+2w+O(w²))δᵢⱼ. In der statischen sphärischen PPN-Normierung A=1−2w+2βw², h=(1+2γw)I bis zur jeweiligen Ordnung erhält man (β,γ)=(5/2,1) bzw. (1,1).

Für die äquatoriale Geodäte von −A dt²+B dx²+C dφ² sind E=A dt/dλ und J=C dφ/dλ konstant. Die Normierung liefert B(dx/dλ)²=E²/A−ε−J²/C mit ε=0 für Licht und ε=1 für massive Testkörper. Areal gilt (x,B,C)=(r,1/A,r²), isotrop (ρ,exp(−2y),ρ²exp(−2y)). Radiales Licht erfüllt daher |dt/dx|=(1+u)² bzw. exp(−2y). Die führende Lichtablenkung ist in beiden Fällen 2(1+γ)m/b. Für den Testkörper im statischen Feld beträgt der [PPN-Faktor](https://arxiv.org/pdf/2201.10202#page=14) vor 6πm/[a(1−e²)] jeweils (2+2γ−β)/3, also 1/2 bzw. 1. Diese Rechnung ist kein vollständiger PPN-Test einer dynamischen Theorie.

[V32Metric.lean](V32Metric.lean) prüft den skalaren Koeffizientenschritt, zwei Polynomidentitäten und die beiden Faktoren. Taylorreste, Wirkungsansatz und Geodätengleichungen sind hier analytisch erläutert. [Weiter zum Vakuumfluss](../ssz-v33/README.md).

## Statische Antwort auf eine konstante Feldverschiebung

Bei festem Materieprofil skalieren die Beiträge unter y → y+a wie K exp(4a), U exp(−2a), W₂ und W₄ exp(2a). Insbesondere bleibt der Gradient gleich, der Vorfaktor des quartischen Terms aber ändert sich. Die Ableitung bei null ist **4K−2U+2W₄**. Die reine Materievariation 4K−2U lässt also den Feldbeitrag aus. [shift_response](../ssz-v36/V36Mass.lean) prüft diese Ableitung. Eine konstante Verschiebung ändert den Fernfeldwert. Sie liefert weder eine Bewegungsgleichung im inhomogenen Außenfeld noch eine Bestimmung der trägen Masse.

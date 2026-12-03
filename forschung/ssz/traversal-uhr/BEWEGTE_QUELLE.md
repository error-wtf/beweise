# Bewegte gebundene Quelle: der Unterschied zwischen sofortigem und mitbewegtem Feld

Das frühere Quellenmodell enthält zwei verschiedene Dynamiken mit derselben stationären Energie. Im instantanen Choquard-Modell ergibt der exakte Galilei-Boost M_i=m_i N. Fügt man wie im Originalvorschlag K Ξ̇²/(2c_Ξ²) zur Lagrangedichte hinzu, ist dieser Schluss nicht mehr zulässig. Die folgende Rechnung untersucht genau diesen Zusatzterm ohne neue Kraft.

Sei ψ im Ruhesystem reell, die Dichte ρ radial, glatt und lokalisiert, mit endlicher Coulombenergie V<0 und Norm N. Bewege das Zentrum gleichförmig mit |v|<c_Ξ und verwende die Schrödinger-Phase mit räumlichem Gradient m_i v/ℏ. In der effektiven Lagrangefunktion des Zentrums (bei fester Norm und bis auf eine totale Zeitableitung der globalen Phase) liefern Zeit- und Raumterm zusammen +m_i N |v|²/2−T. Das Feld auf dem mitbewegten Profil erfüllt

    −K[Δ−(v·∇)²/c_Ξ²] Ξ_v = g ρ.

Denn Ξ̇=−v·∇Ξ. Der positive Fourier-Nenner ist |k|²−(k·v)²/c_Ξ². Eliminieren des Feldes bei abfallender Randbedingung ergibt +g∫Ξ_v ρ/2 in der Lagrangefunktion (nicht das Doppelte). Da |ρ̂|² radial ist, trennt sich der Winkelmittelwert vom vorhandenen Coulombintegral. Mit b=|v|/c_Ξ folgt exakt auf dieser Familie:

    L_eff(v)=m_i N |v|²/2−T−V A(b),
    A(b)=∫₀¹ du/(1−b²u²)=atanh(b)/b,  A(0)=1.

Bei kleinem b ist A=1+b²/3+O(b⁴). Für 0≤b≤b₀<1 ist der punktweise Rest nach dem quadratischen Term höchstens b⁴/(1−b₀²). Deshalb ist die Translations-Trägheit (Hesse-Matrix von L_eff bei v=0) isotrop, mit Wert

    M_trans=m_i N−2V/(3c_Ξ²)=m_i N+4T/(3c_Ξ²)   (am Virialpunkt).

Unabhängige Kontrolle am ruhenden Profil: kanonischer räumlicher Feldimpuls −(K/c_Ξ²)∫Ξ̇∇Ξ liefert zur ersten Ordnung den Trägheitstensor (K/c_Ξ²)∫∂ᵢΞ ∂ⱼΞ. Radial ist er proportional zu δᵢⱼ/3; partielle Integration in der statischen Feldgleichung gibt K∫|∇Ξ|²/2=−V. Gleicher Koeffizient mit gleichem Vorzeichen. Bei festem v darf man dagegen nicht einfach das statische Feld einsetzen, um die höheren Ordnungen zu bestimmen.

Das Resultat gilt für die mitbewegte radiale Dichte bei stationär eliminiertem Feld; es ist **kein Existenzsatz für eine Familie frei reisender Solitonen**. Auf einem normierten glatten Lösungszweig mit in v gerader innerer Form und stationärem Ruheprofil beeinflusst eine Formänderung ab Ordnung v² den quadratischen Koeffizienten nicht (erste Formvariation bei fester Norm null). Weder die Existenz noch die Stabilität dieses Zweigs wird voraussetzungslos behauptet. Für nicht-radiale Dichten tritt der Tensor an die Stelle des Faktors 1/3.

Aktive und passive statische skalare Ladung bleiben gN (Fluss bzw. Antwort auf ein konstantes externes Ξ). Der Zusatz zur Translations-Trägheit ist POSITIV, während E_bind=T+V=−T negativ ist. Bei c_Ξ→∞ verschwindet er. Ein kinetischer Feldterm allein macht aus diesem Modell also keine universell an die gesamte Ruheenergie gekoppelte Gravitation. Die metrische relativistische Referenzwirkung in README.md zeigt, welche zusätzliche universelle Kopplung dies leisten würde; aus einem unitären Referenz-Coin folgt sie nicht.

Gegenprobe Geometrie, getrennt von dieser Quelle: neutral.py setzt eine lokale neutrale skalartensorielle Anfangslösung mit (r,f,h,φ,φ′)=(1,1,1,1,−1/3) in alle vier ursprünglichen Feldgleichungen ein. Die rationale rechte Seite ist dort regulär, also existiert eine lokale Lösung. Im entkoppelten Maxwell-Block, Z=v₁V und dr/dr*=√(fh), hat die reduzierte Dichte nach konstanter Normierung die Koeffizienten 1,−1,−L f/r² vor Ż²,(∂*Z)²,Z². Gültig für L>0 und reguläre Pivots, KEINE Fortsetzung zum elektrischen Produktionsmitglied. Kein räumlicher Metrikkoeffizient des Traversalwalks wurde dadurch festgelegt.

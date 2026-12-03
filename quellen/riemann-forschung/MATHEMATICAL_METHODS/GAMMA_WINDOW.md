# Mellin-Fenster: Positivteil statt punktweiser Schranke

Status: analytische Herleitung, keine Lean-Formalisation und kein Neuheitsclaim. Rekonstruiert den Mechanismus aus Rubinstein V2 §II.1; die Gamma-Schranke unten ist direkt hergeleitet. Unabhängiger Consumer, kein arithmetischer Producer.

## Satz mit offen gelegten Voraussetzungen

Seien θ<κ reell, g reell messbar auf [0,∞) und |g(u)|≤C e^{κu} fast überall. F(s)=∫₀∞g(u)e^(−su)du sei zunächst für Re s>κ definiert, meromorph auf Re s>θ fortgesetzt und dort ohne Pole auf der reellen Achse. Setze g₊=max(g,0). Wähle eine feste rechte Fensterlänge λ>1, ein Zentrum 1<m<λ und einen festen hinreichend großen σ>κ. Für eine unbeschränkte Folge U setze j(U) so, dass j(U)+1 nächstgelegene positive ganze Zahl zu (σ−κ)mU ist. Hinreichende Fensterannahme für einen festen C₀:

    ∫_[U,λU] g₊(u) u^j e^(−σu)/j! du ≤ C₀(σ−θ)^(−j) .

Dann besitzt F keinen Pol in Re s>θ. Die Annahme folgt insbesondere aus g(u)≤B e^{θu} fast überall in jedem dieser Fenster, mit einem konstanten B. Sie benötigt aber keine punktweise obere Schranke, wenn das gewichtete Integral unabhängig kontrollierbar ist.

## Nachweis

Schreibe I(v)=v−1−log v (v>0). Für X mit Gamma-Dichte x^(k−1)e^(−x)/(k−1)! und ganzem k≥1 gilt E exp(tX)=(1−t)^(−k) für t<1; die Gamma-Integration ergibt dies exakt. Für a<1 auf {X≤ka} und t<0 gilt e^(tX)≥e^(tka); für b>1 auf {X≥kb} und 0<t<1 ebenso. Markov mit t=1−1/a bzw. t=1−1/b liefert beide Schranken e^(−kI(a)) und e^(−kI(b)). Für k=j+1, X=(σ−κ)u, sind a→1/m und b→λ/m. Also beträgt der relative Schwanz höchstens 2e^(−ck) für hinreichend große U und jedes feste 0<c<min(I(1/m),I(λ/m)). Da I′(v)=1−1/v, steigt I(1/m) mit m und fällt I(λ/m) mit m. Das Maximum der kleineren Rate liegt beim Schnitt und ergibt m=(λ−1)/log λ. Diese Wahl optimiert nur die hergeleitete Schwanzrate, nicht den arithmetischen Fehler.

Wähle jetzt σ so groß, dass log((σ−θ)/(σ−κ))<c. Dann trägt der Bereich außerhalb des Fensters höchstens 2C e^(−ck)(σ−κ)^(−k)=O((σ−θ)^(−j)) bei. Innerhalb gilt die angenommene Schranke. Für A_j(s)=(−1)^j F^(j)(s)/j! folgt durch Ableiten unter dem Integral (jede kompakte Teilmenge Re s>κ hat exponentielle Dominanz):

    |A_j(σ+it)| + A_j(σ) ≤ 2∫₀∞g₊(u)u^j e^(−σu)/j!du ≪ (σ−θ)^(−j),

uniform in t. Ist ρ ein Pol rechts von θ, setze R gleich dem Minimum von σ−θ und dem Abstand vom reellen σ zum nächsten Pol, wobei ohne Pol im offenen σ−θ-Kreis R=σ−θ. Es gibt einen Pol mit σ−Re ρ<R: im ersten Fall aus dem angenommenen Pol rechts θ, im zweiten durch horizontale Projektion des nächstgelegenen, nichtreellen Pols. Auf der vertikalen Geraden verschiebe den Mittelpunkt σ+i Im ρ geringfügig, sodass ein eindeutiger nächster Pol im Abstand d<R liegt. Lokal beeinflussen nur endlich viele Pole in einer kompakten Scheibe innerhalb Re>θ die Wahl; Gleichabstände verschiedener solcher Pole haben höchstens einen Punkt auf der Geraden oder keinen, weil alle links von σ liegen. Wähle r zwischen d und R, kleiner als der Abstand zum zweitnächsten Pol. Am reellen Zentrum liefert Cauchy |A_j(σ)|≪r^(−j). Am verschobenen Zentrum liefert die Subtraktion des Hauptteils c_m/(s−ρ)^m+⋯+c_1/(s−ρ) den Betrag asymptotisch mindestens C₁ j^(m−1)d^(−j), weil die kleineren Polordnungen in j niedrigere Grade haben; der holomorphe Rest ist O(r^(−j)). Das widerspricht entlang j→∞ der Fensterabschätzung. Keine Aussage über eine Fortsetzung der Dirichletreihe durch Pole.

## Einsatz für P und Grenze

Für g(u)=P(e^u), κ=2, θ∈(1/2,1) liefert Mellin-Poltransfer die fortgesetzte Funktion. Die Stelle 1 ist hebbar; auf der reellen Strecke (θ,1) no-zero über alternierende Reihe, und rechts von 1 im Eulergebiet. Nullstellen mit Re ρ>θ würden Pole liefern. λ=3/2 reproduziert das qualitative Fensterkriterium. Eine feste λ>1 ist wesentlich für diese Wahl eines festen σ: bei λ→1 bricht die Schwanzrate gegen 0 ein. Einzelne gute x-Werte oder ein Mittel mit unpassendem Gewicht genügen nicht. Weder der Punkt- noch der Integralinput ist für die Primzahlsumme bewiesen.

Kontrollbeispiel zur Richtung: g(u)=e^{a u}cos(bu), θ<a<κ, b≠0, erfüllt die Grobschranke und hat exakt Pole a±ib. Daher kann die gamma-gewichtete Fensterannahme dafür nicht auf einer unbeschränkten Folge gelten, obwohl g an unbeschränkt vielen Stellen negativ ist. Das demonstriert die Relevanz der Quantoren; es testet keine Xi-Aussage.

## Schärfere Negativkontrolle: das signierte Mittel allein ist falsch

Für denselben g gilt exakt, mit k=j+1,

    ∫₀∞ g(u)u^j e^(−σu)/j! du = Re (σ−a−ib)^(−k).

Wähle |b| so groß, dass (σ−a)²+b²>(σ−θ)². Dann erfüllt das *absolute signierte Mittel* auf der ganzen Halbgeraden die Zielabschätzung O((σ−θ)^(−j)); sein Unterschied zum signierten Fenstermittel ist durch denselben Schwanz wie oben kontrolliert. Also erfüllt auch der Betrag des signierten Fenstermittels diese Abschätzung, sogar auf allen hinreichend späten Fenstern. Die Pole a±ib bleiben. Konkrete getrennte Parameter: θ=1/2, a=3/4, κ=2, σ=300, λ=3/2, m=5/4 und b=16. Der Unterschied zwischen Vorzeichenmittel und Positivteil ist hier ein nachprüfbares Hindernis, nicht nur eine Frage der Abschätzungsgüte.

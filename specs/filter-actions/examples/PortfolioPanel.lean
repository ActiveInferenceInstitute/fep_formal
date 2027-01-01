import FepSketches.composed

/-!
# Directional forecasts on the frozen 2024 ECB panel

Source © European Central Bank. The rows below reproduce ecb-2024.csv
in chronological order, as YYYYMMDD and the USD and GBP rates per euro
multiplied by 100000. The Python test checks every field against the CSV.
A strict increase is positive and a tie is not. The lag is always USD.

The first 160 overlapping triples fit the two probabilities. The last
94 evaluate those frozen probabilities on the next observed interval.
The calculations concern this panel alone.
-/

namespace FilterActions.PortfolioPanel

open FEPComposed.PortfolioCalibration

noncomputable section

abbrev Quote := ℕ × ℕ × ℕ

def panel : List Quote := [
  (20240102, 109560, 86645), (20240103, 109190, 86470), (20240104, 109530, 86278),
  (20240105, 109210, 86210), (20240108, 109460, 86150), (20240109, 109400, 85938),
  (20240110, 109460, 86023), (20240111, 109870, 86145), (20240112, 109420, 85950),
  (20240115, 109450, 86075), (20240116, 108820, 86078), (20240117, 108770, 85818),
  (20240118, 108750, 85773), (20240119, 108870, 85825), (20240122, 108900, 85575),
  (20240123, 108720, 85493), (20240124, 109050, 85543), (20240125, 108930, 85538),
  (20240126, 108710, 85368), (20240129, 108230, 85250), (20240130, 108460, 85628),
  (20240131, 108370, 85435), (20240201, 108140, 85353), (20240202, 108830, 85263),
  (20240205, 107460, 85595), (20240206, 107430, 85460), (20240207, 107760, 85305),
  (20240208, 107580, 85378), (20240209, 107720, 85440), (20240212, 107730, 85391),
  (20240213, 107930, 85098), (20240214, 107130, 85258), (20240215, 107430, 85635),
  (20240216, 107680, 85605), (20240219, 107760, 85448), (20240220, 108020, 85660),
  (20240221, 108090, 85619), (20240222, 108440, 85625), (20240223, 108340, 85340),
  (20240226, 108520, 85495), (20240227, 108560, 85620), (20240228, 108080, 85548),
  (20240229, 108260, 85655), (20240301, 108130, 85588), (20240304, 108460, 85583),
  (20240305, 108490, 85543), (20240306, 108740, 85498), (20240307, 108950, 85445),
  (20240308, 109320, 85168), (20240311, 109260, 85208), (20240312, 109160, 85458),
  (20240313, 109390, 85451), (20240314, 109250, 85420), (20240315, 108920, 85410),
  (20240318, 108920, 85525), (20240319, 108540, 85445), (20240320, 108440, 85438),
  (20240321, 109070, 85678), (20240322, 108230, 85795), (20240325, 108350, 85698),
  (20240326, 108550, 85846), (20240327, 108160, 85768), (20240328, 108110, 85510),
  (20240402, 107490, 85510), (20240403, 107830, 85713), (20240404, 108520, 85788),
  (20240405, 108410, 85773), (20240408, 108230, 85795), (20240409, 108670, 85663),
  (20240410, 108600, 85515), (20240411, 107290, 85525), (20240412, 106520, 85424),
  (20240415, 106560, 85405), (20240416, 106370, 85440), (20240417, 106380, 85400),
  (20240418, 106790, 85628), (20240419, 106530, 85620), (20240422, 106320, 86328),
  (20240423, 106740, 86050), (20240424, 106860, 85945), (20240425, 107200, 85675),
  (20240426, 107140, 85643), (20240429, 107200, 85493), (20240430, 107180, 85478),
  (20240502, 106980, 85538), (20240503, 107440, 85573), (20240506, 107760, 85660),
  (20240507, 107660, 85805), (20240508, 107430, 86083), (20240509, 107320, 85995),
  (20240510, 107790, 86055), (20240513, 107950, 86023), (20240514, 107960, 85983),
  (20240515, 108320, 85840), (20240516, 108660, 85850), (20240517, 108440, 85685),
  (20240520, 108610, 85548), (20240521, 108640, 85440), (20240522, 108300, 85165),
  (20240523, 108540, 85175), (20240524, 108400, 85241), (20240527, 108430, 85070),
  (20240528, 108820, 85080), (20240529, 108570, 85130), (20240530, 108150, 85105),
  (20240531, 108520, 85365), (20240603, 108420, 85175), (20240604, 108650, 85143),
  (20240605, 108720, 85048), (20240606, 108650, 85088), (20240607, 108980, 85120),
  (20240610, 107560, 84565), (20240611, 107300, 84198), (20240612, 107650, 84365),
  (20240613, 107840, 84468), (20240614, 106860, 84205), (20240617, 107120, 84573),
  (20240618, 107150, 84540), (20240619, 107490, 84455), (20240620, 107190, 84513),
  (20240621, 106880, 84531), (20240624, 107300, 84730), (20240625, 107140, 84465),
  (20240626, 106890, 84453), (20240627, 106960, 84590), (20240628, 107050, 84638),
  (20240701, 107450, 84790), (20240702, 107290, 84755), (20240703, 107580, 84680),
  (20240704, 108000, 84663), (20240705, 108240, 84613), (20240708, 108350, 84410),
  (20240709, 108140, 84491), (20240710, 108250, 84518), (20240711, 108550, 84305),
  (20240712, 108900, 84029), (20240715, 109070, 84045), (20240716, 109020, 84058),
  (20240717, 109340, 83915), (20240718, 109300, 84175), (20240719, 108900, 84280),
  (20240722, 108880, 84215), (20240723, 108600, 84073), (20240724, 108480, 83973),
  (20240725, 108510, 84280), (20240726, 108600, 84378), (20240729, 108170, 84345),
  (20240730, 108240, 84260), (20240731, 108280, 84380), (20240801, 107890, 84328),
  (20240802, 108350, 85000), (20240805, 109660, 85878), (20240806, 109150, 85998),
  (20240807, 109220, 85808), (20240808, 109300, 86093), (20240809, 109170, 85708),
  (20240812, 109250, 85554), (20240813, 109310, 85458), (20240814, 110190, 85783),
  (20240815, 110110, 85615), (20240816, 109940, 85128), (20240819, 110410, 85243),
  (20240820, 110840, 85194), (20240821, 111160, 85303), (20240822, 111350, 84943),
  (20240823, 111210, 84733), (20240826, 111630, 84645), (20240827, 111620, 84438),
  (20240828, 111170, 84163), (20240829, 110880, 84175), (20240830, 110870, 84120),
  (20240902, 110610, 84218), (20240903, 110350, 84085), (20240904, 110500, 84248),
  (20240905, 110970, 84318), (20240906, 111030, 84293), (20240909, 110430, 84365),
  (20240910, 110310, 84265), (20240911, 110430, 84375), (20240912, 110160, 84460),
  (20240913, 110810, 84475), (20240916, 111260, 84278), (20240917, 111390, 84278),
  (20240918, 111240, 84225), (20240919, 111560, 83953), (20240920, 111660, 83910),
  (20240923, 111190, 83518), (20240924, 111330, 83220), (20240925, 111940, 83653),
  (20240926, 111550, 83428), (20240927, 111580, 83338), (20240930, 111960, 83543),
  (20241001, 110860, 83193), (20241002, 110710, 83288), (20241003, 110390, 84258),
  (20241004, 110290, 83735), (20241007, 109820, 83918), (20241008, 109820, 83778),
  (20241009, 109570, 83740), (20241010, 109320, 83686), (20241011, 109380, 83705),
  (20241014, 109150, 83665), (20241015, 109030, 83355), (20241016, 108970, 83605),
  (20241017, 108660, 83455), (20241018, 108470, 83165), (20241021, 108530, 83315),
  (20241022, 108210, 83340), (20241023, 107670, 83148), (20241024, 108010, 83210),
  (20241025, 108250, 83358), (20241028, 108180, 83290), (20241029, 107740, 83020),
  (20241030, 108150, 83425), (20241031, 108820, 83753), (20241101, 108850, 83998),
  (20241104, 109040, 84063), (20241105, 108970, 83920), (20241106, 106950, 83223),
  (20241107, 107850, 83185), (20241108, 107720, 83188), (20241111, 106510, 82680),
  (20241112, 106170, 82835), (20241113, 106290, 83413), (20241114, 105330, 83158),
  (20241115, 105830, 83455), (20241118, 105520, 83560), (20241119, 105780, 83638),
  (20241120, 105620, 83380), (20241121, 105260, 83273), (20241122, 104120, 83205),
  (20241125, 104950, 83465), (20241126, 105220, 83480), (20241127, 105310, 83400),
  (20241128, 105420, 83230), (20241129, 105620, 83205), (20241202, 105070, 82898),
  (20241203, 105120, 83123), (20241204, 104920, 82830), (20241205, 105400, 82800),
  (20241206, 105810, 82855), (20241209, 105680, 82805), (20241210, 105270, 82555),
  (20241211, 105070, 82458), (20241212, 104910, 82428), (20241213, 105180, 83043),
  (20241216, 104980, 82945), (20241217, 104970, 82648), (20241218, 104960, 82520),
  (20241219, 103950, 82445), (20241220, 103900, 82965), (20241223, 103930, 82995),
  (20241224, 103950, 82805), (20241227, 104350, 83098), (20241230, 104440, 82950),
  (20241231, 103890, 82918)
]

def ordered : List Quote → Bool
  | [] => true
  | [x] => decide (0 < x.2.1 ∧ 0 < x.2.2)
  | x :: y :: rest =>
    decide (x.1 < y.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2) && ordered (y :: rest)

structure Event where
  lag : Bool
  usd : Bool
  gbp : Bool

def targets : List Quote → List Event
  | x :: y :: z :: rest =>
    ⟨decide (x.2.1 < y.2.1), decide (y.2.1 < z.2.1), decide (y.2.2 < z.2.2)⟩ ::
      targets (y :: z :: rest)
  | _ => []

def train := (targets panel).take 160

def test := (targets panel).drop 160

abbrev Counts := ℕ × ℕ × ℕ

def counts (xs : List Event) : Counts :=
  (xs.length, xs.countP Event.usd, xs.countP Event.gbp)

def up (xs : List Event) := xs.filter Event.lag

def other (xs : List Event) := xs.filter (fun e ↦ !e.lag)

theorem chronological : ordered panel = true := by decide +kernel

theorem split_sizes :
    panel.length = 256 ∧ train.length = 160 ∧ test.length = 94 := by
  decide +kernel

theorem fit_counts : counts (up train) = (87, 44, 35) ∧ counts (other train) = (73, 44, 33) := by
  decide +kernel

theorem test_counts : counts (up test) = (43, 22, 16) ∧ counts (other test) = (51, 20, 22) := by
  decide +kernel

theorem pooled_counts : counts train = (160, 88, 68) ∧ counts test = (94, 42, 38) := by
  decide +kernel

def event (isUSD : Bool) (e : Event) := if isUSD then e.usd else e.gbp

def positives (isUSD : Bool) (c : Counts) := if isUSD then c.2.1 else c.2.2

def fitted (isUSD : Bool) (c : Counts) : ℝ := (positives isUSD c : ℝ) / c.1

def bs (n k p : ℝ) := k*(1-p)^2 + (n-k)*p^2

theorem pool (n k m l p : ℝ) :
    bs n k p + bs m l p = bs (n+m) (k+l) p := by
  unfold bs
  ring

def terms (isUSD : Bool) (c : Counts) (p : ℝ) :=
  bs c.1 (positives isUSD c) p

def loss (isUSD : Bool) (p : ℝ) (e : Event) :=
  (p - (if event isUSD e then (1:ℝ) else 0))^2

theorem count_loss (isUSD : Bool) (p : ℝ) (xs : List Event) :
    (xs.map (loss isUSD p)).sum = terms isUSD (counts xs) p := by
  have he (ys : List Event) : positives isUSD (counts ys) = ys.countP (event isUSD) := by
    cases isUSD <;> rfl
  unfold terms
  rw [he]
  simp only [counts]
  induction xs with
  | nil => simp [bs]
  | cons e xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, List.countP_cons]
    cases h : event isUSD e <;> simp [bs, loss, h] <;> ring

theorem grouped_loss (isUSD : Bool) (p : Bool → ℝ) (xs : List Event) :
    (xs.map (fun e ↦ loss isUSD (p e.lag) e)).sum =
      terms isUSD (counts (up xs)) (p true) + terms isUSD (counts (other xs)) (p false) := by
  simp_rw [← count_loss]
  unfold up other
  induction xs with
  | nil => simp
  | cons e xs ih =>
    cases h : e.lag <;> simp [h, ih, add_assoc, add_left_comm]

theorem sum_rows (xs : List Event) (f : Event → ℝ) :
    (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.map_cons, List.sum_cons]
    exact congrArg (f e + ·) ih

/-- The score evaluates each observation. The following identity
reduces that finite sample score to two sets of integer counts. -/
def empirical (isUSD : Bool) (p : Bool → ℝ) (xs : List Event) (h : 0 < xs.length) : ℝ :=
  letI : Nonempty (Fin xs.length) := ⟨⟨0,h⟩⟩
  grouped (fun i : Fin xs.length ↦ (xs.get i).lag)
    (bit (fun i ↦ event isUSD (xs.get i))) p

theorem empirical_eq (isUSD : Bool) (p : Bool → ℝ) (xs : List Event) (h : 0 < xs.length) :
    empirical isUSD p xs h =
      (terms isUSD (counts (up xs)) (p true) +
        terms isUSD (counts (other xs)) (p false)) / xs.length := by
  let _ : Nonempty (Fin xs.length) := ⟨⟨0,h⟩⟩
  unfold empirical grouped
  rw [avg_sum, Fintype.card_fin, ← grouped_loss, ← sum_rows]
  rfl

def predict (isUSD useLag lag : Bool) :=
  fitted isUSD (counts (if useLag then (if lag then up train else other train) else train))

def held (isUSD useLag : Bool) :=
  empirical isUSD (predict isUSD useLag) test (by rw [split_sizes.2.2]; decide)

theorem conditional (isUSD : Bool) :
    held isUSD true =
      (terms isUSD (43,22,16) (fitted isUSD (87,44,35)) +
        terms isUSD (51,20,22) (fitted isUSD (73,44,33))) / 94 := by
  rw [held, empirical_eq]
  simp only [predict, ↓reduceIte, Bool.false_eq_true, test_counts.1, test_counts.2,
    fit_counts.1, fit_counts.2, split_sizes.2.2, Nat.cast_ofNat]

theorem unconditional (isUSD : Bool) :
    held isUSD false =
      terms isUSD (94,42,38) (fitted isUSD (160,88,68)) / 94 := by
  rw [held, empirical_eq]
  simp only [predict, ↓reduceIte, Bool.false_eq_true, test_counts.1, test_counts.2,
    pooled_counts.1, split_sizes.2.2, Nat.cast_ofNat, terms, pool]
  cases isUSD <;> norm_num [positives]

theorem usd_scores :
    held true true = 507500285 / 1895754447 ∧ held true false = 4847 / 18800 := by
  rw [conditional, unconditional]
  norm_num [terms, bs, fitted, positives]

theorem gbp_scores :
    held false true = 456137960 / 1895754447 ∧ held false false = 18143 / 75200 := by
  rw [conditional, unconditional]
  norm_num [terms, bs, fitted, positives]

def saved (isUSD : Bool) := held isUSD false - held isUSD true

theorem usd_saved : saved true = -7495394753 / 758301778800 := by
  rw [saved, usd_scores.1, usd_scores.2]
  norm_num

theorem gbp_saved : saved false = 1980815743 / 3033207115200 := by
  rw [saved, gbp_scores.1, gbp_scores.2]
  norm_num

theorem opposite_signs : saved true < 0 ∧ 0 < saved false := by
  rw [usd_saved, gbp_saved]
  norm_num

end

end FilterActions.PortfolioPanel

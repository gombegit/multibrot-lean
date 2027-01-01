/-
Private general-degree Multibrot. One sample mark on each of four
genuine DISTINCT global flower lines determines the complete linked
ideal line configuration. No restriction to the local star interval
is made: every real point on each actual entire lifted flower line
has the same linear order relative to each other line.
-/
module
public import GeneralMultibrot.ActualStarGlobalCoverMark

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualCircleAlternation GeneralMultibrot.ActualLinkedCircleWidth
open GeneralMultibrot.ActualDiskMarkedWidth GeneralMultibrot.ActualDiskRectangleExistence
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.SatelliteTwoCoords (chi)
noncomputable section
namespace GeneralMultibrot.ActualGlobalFlowerLineOrder
set_option maxHeartbeats 1700000

/-- Exactly one endpoint of the other pair lies between the first
pair's two endpoints on the finite ideal real axis. -/
def RealLinked (a b c d:ℝ):Prop:=
  (min a b<c∧c<max a b∧(d<min a b∨max a b<d))∨
  (min a b<d∧d<max a b∧(c<min a b∨max a b<c))

theorem chi_real_injective:Injective (fun x:ℝ=>chi (x:ℂ)) := by
  intro x y he
  exact ofReal_injective ((cay_chi_real x).symm.trans ((congrArg SatelliteTwoCoords.cay he).trans (cay_chi_real y)))

/-- Circular alternation after a genuine Cayley coordinate forces
real-axis alternation. If both or neither opposite endpoints were
between the first pair, the corresponding real closed segment would
give a forbidden connected circle subset avoiding the other pair. -/
theorem real_linked_of_actual_circle {a b c d:ℝ}
    (hab:a≠b)(hac:a≠c)(had:a≠d)(hbc:b≠c)(hbd:b≠d)(hcd:c≠d)
    (hCircular:∃α β γ δ:ℝ,phaseAngle α=chi (a:ℂ)∧phaseAngle β=chi (c:ℂ)∧
      phaseAngle γ=chi (b:ℂ)∧phaseAngle δ=chi (d:ℂ)∧
      α<β∧α<γ∧α<δ∧β<α+1∧γ<α+1∧δ<α+1∧
      ((β<γ∧γ<δ)∨(δ<γ∧γ<β))) : RealLinked a b c d := by
  let F:=fun x:ℝ=>chi (x:ℂ)
  have hFc:Continuous F:=by
    apply continuous_iff_continuousAt.2
    intro t
    unfold F chi
    fun_prop (disch:=exact real_add_I_ne t)
  have hOrder:LinkedDiskSides ({F a}:Set ℂ) {F b} {F c} {F d}:=by
    rintro _ rfl _ rfl _ rfl _ rfl;exact hCircular
  obtain ⟨hNo1,hNo2⟩:=linked_sides_nonconnection hOrder rfl rfl rfl rfl
  have hSegment(x y:ℝ):IsPreconnected (F '' Icc (min x y) (max x y))∧
      F '' Icc (min x y) (max x y)⊆sphere (0:ℂ) 1∧
      F x∈F '' Icc (min x y) (max x y)∧F y∈F '' Icc (min x y) (max x y):=by
    refine ⟨isPreconnected_Icc.image _ hFc.continuousOn,?_,⟨x,⟨min_le_left _ _,le_max_left _ _⟩,rfl⟩,
      ⟨y,⟨min_le_right _ _,le_max_right _ _⟩,rfl⟩⟩
    rintro z ⟨t,ht,rfl⟩
    exact mem_sphere_zero_iff_norm.2 (chi_real_norm t)
  have hAvoid(x y z:ℝ)(hz:z∉Icc (min x y) (max x y)):F z∉F '' Icc (min x y) (max x y):=by
    rintro ⟨t,ht,he⟩
    exact hz (chi_real_injective he ▸ ht)
  have hcE:c≠min a b∧c≠max a b:=by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h];exact ⟨hac.symm,hbc.symm⟩
    · rw [min_eq_right h,max_eq_left h];exact ⟨hbc.symm,hac.symm⟩
  have hdE:d≠min a b∧d≠max a b:=by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h];exact ⟨had.symm,hbd.symm⟩
    · rw [min_eq_right h,max_eq_left h];exact ⟨hbd.symm,had.symm⟩
  by_cases hC:c∈Ioo (min a b) (max a b) <;> by_cases hD:d∈Ioo (min a b) (max a b)
  · exfalso
    obtain ⟨hPc,hPn,hPc1,hPd1⟩:=hSegment c d
    have hSmall:min c d>min a b:=lt_min hC.1 hD.1
    have hBig:max c d<max a b:=max_lt_iff.2 ⟨hC.2,hD.2⟩
    have hAx:a∉Icc (min c d) (max c d):=by
      intro he
      rcases le_total a b with h|h
      · rw [min_eq_left h] at hSmall;exact hSmall.not_ge he.1
      · rw [max_eq_left h] at hBig;exact hBig.not_ge he.2
    have hBx:b∉Icc (min c d) (max c d):=by
      intro he
      rcases le_total a b with h|h
      · rw [max_eq_right h] at hBig;exact hBig.not_ge he.2
      · rw [min_eq_right h] at hSmall;exact hSmall.not_ge he.1
    exact hNo2 _ hPc hPn hPc1 hPd1 (hAvoid c d a hAx) (hAvoid c d b hBx)
  · exact Or.inl ⟨hC.1,hC.2,by
      rcases lt_or_gt_of_ne hdE.1 with h|h
      · exact Or.inl h
      · exact Or.inr (lt_of_le_of_ne (le_of_not_gt fun he=>hD ⟨h,he⟩) hdE.2.symm)⟩
  · exact Or.inr ⟨hD.1,hD.2,by
      rcases lt_or_gt_of_ne hcE.1 with h|h
      · exact Or.inl h
      · exact Or.inr (lt_of_le_of_ne (le_of_not_gt fun he=>hC ⟨h,he⟩) hcE.2.symm)⟩
  · exfalso
    obtain ⟨hPc,hPn,hPa1,hPb1⟩:=hSegment a b
    have hcX:c∉Icc (min a b) (max a b):=fun h=>hC
      ⟨lt_of_le_of_ne h.1 hcE.1.symm,lt_of_le_of_ne h.2 hcE.2⟩
    have hdX:d∉Icc (min a b) (max a b):=fun h=>hD
      ⟨lt_of_le_of_ne h.1 hdE.1.symm,lt_of_le_of_ne h.2 hdE.2⟩
    exact hNo1 _ hPc hPn hPa1 hPb1 (hAvoid a b c hcX) (hAvoid a b d hdX)

/-- Two genuine connected disjoint real intervals have a single
strict order, determined by any one choice of sample points. -/
theorem constant_real_order {A B:Set ℝ}(HA:IsPreconnected A)(HB:IsPreconnected B)
    (hDis:Disjoint A B){a b:ℝ}(ha:a∈A)(hb:b∈B)(hab:a<b):
    ∀x∈A,∀y∈B,x<y := by
  intro x hx y hy
  have hxb:x<b:=by
    by_contra! h
    exact disjoint_left.1 hDis (HA.Icc_subset ha hx ⟨hab.le,h⟩) hb
  by_contra! he
  exact disjoint_left.1 hDis hx (HB.Icc_subset hy hb ⟨he,hxb.le⟩)

/-- One alternating sample from four entire connected disjoint global
ideal lines forces all choices of their endpoint marks to alternate. -/
theorem complete_real_line_link {A B C D:Set ℝ}
    (HA:IsPreconnected A)(HB:IsPreconnected B)(HC:IsPreconnected C)(HD:IsPreconnected D)
    (hAB:Disjoint A B)(hAC:Disjoint A C)(hAD:Disjoint A D)(hBC:Disjoint B C)(hBD:Disjoint B D)(hCD:Disjoint C D)
    {a b c d:ℝ}(ha:a∈A)(hb:b∈B)(hc:c∈C)(hd:d∈D)(hLink:RealLinked a b c d):
    ∀x∈A,∀y∈B,∀z∈C,∀w∈D,RealLinked x y z w := by
  intro x hx y hy z hz w hw
  have hne:a≠b:=fun he=>disjoint_left.1 hAB (he ▸ ha) hb
  rcases lt_or_gt_of_ne hne with h|h
  · have hxy:=constant_real_order HA HB hAB ha hb h x hx y hy
    rw [RealLinked,min_eq_left h.le,max_eq_right h.le] at hLink
    rw [RealLinked,min_eq_left hxy.le,max_eq_right hxy.le]
    rcases hLink with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
    · exact Or.inl ⟨constant_real_order HA HC hAC ha hc h1 x hx z hz,
        constant_real_order HC HB hBC.symm hc hb h2 z hz y hy,
        h3.elim (fun h=>Or.inl (constant_real_order HD HA hAD.symm hd ha h w hw x hx))
          (fun h=>Or.inr (constant_real_order HB HD hBD hb hd h y hy w hw))⟩
    · exact Or.inr ⟨constant_real_order HA HD hAD ha hd h1 x hx w hw,
        constant_real_order HD HB hBD.symm hd hb h2 w hw y hy,
        h3.elim (fun h=>Or.inl (constant_real_order HC HA hAC.symm hc ha h z hz x hx))
          (fun h=>Or.inr (constant_real_order HB HC hBC hb hc h y hy z hz))⟩
  · have hxy:=constant_real_order HB HA hAB.symm hb ha h y hy x hx
    rw [RealLinked,min_eq_right h.le,max_eq_left h.le] at hLink
    rw [RealLinked,min_eq_right hxy.le,max_eq_left hxy.le]
    rcases hLink with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
    · exact Or.inl ⟨constant_real_order HB HC hBC hb hc h1 y hy z hz,
        constant_real_order HC HA hAC.symm hc ha h2 z hz x hx,
        h3.elim (fun h=>Or.inl (constant_real_order HD HB hBD.symm hd hb h w hw y hy))
          (fun h=>Or.inr (constant_real_order HA HD hAD ha hd h x hx w hw))⟩
    · exact Or.inr ⟨constant_real_order HB HD hBD hb hd h1 y hy w hw,
        constant_real_order HD HA hAD.symm hd ha h2 w hw x hx,
        h3.elim (fun h=>Or.inl (constant_real_order HC HB hBC.symm hc hb h z hz y hy))
          (fun h=>Or.inr (constant_real_order HA HC hAC ha hc h x hx z hz))⟩

/-- Whole ordinary line of a specific actual marked end transition. -/
def wholeLine {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){e f:ι}{T T':ℂ→ℂ}(W:Lift (P e) (P f) (h e) (h f) T T'):Set ℝ:=
  range (hpEndMark H W)

theorem wholeLine_connected {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){e f:ι}{T T':ℂ→ℂ}(W:Lift (P e) (P f) (h e) (h f) T T') :
    IsPreconnected (wholeLine H W) := isPreconnected_range (hpEndMark_order H W).1

theorem distinct_wholeLines_disjoint {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){e f base:ι}{T T' U U':ℂ→ℂ}
    (W:Lift (P e) (P base) (h e) (h base) T T')
    (Z:Lift (P f) (P base) (h f) (h base) U U')(hne:e≠f) :
    Disjoint (wholeLine H W) (wholeLine H Z) := by
  refine disjoint_left.2 ?_
  rintro z ⟨x,rfl⟩ ⟨y,he⟩
  have hShared (r:ℝ)(hr:r=hpEndMark H W x)(m':HPOrdinaryPoint H base r)(hm':m'.e=f):e=f:=by
    subst r
    have h: e=m'.e:=(actual_shared_HP_ordinary_point H (hpEndOrdinaryPoint H W x) m').1
    exact h.trans hm'
  exact hne (hShared _ he (hpEndOrdinaryPoint H Z y) rfl)

end GeneralMultibrot.ActualGlobalFlowerLineOrder

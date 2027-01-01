/- Normalize actual physical and intrinsic circular labels relative
to one genuine anchor. Order then becomes the ordinary order on [0,1),
so comparison with finite root lattices is unambiguous. -/
module
public import GeneralMultibrot.ActualAKLSGlobalHybridCircularLabels

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualAKLSGlobalHybridRayOrder GeneralMultibrot.ActualAKLSGlobalHybridCircularLabels
namespace GeneralMultibrot.ActualAKLSRelativeCircleOrder
set_option maxHeartbeats 3000000

lemma actual_angle_in_one_turn {u:ℂ}(hu:‖u‖=1)(a:ℝ):
    ∃t∈Ico a (a+1),phaseAngle t=u:=by
  obtain ⟨s,hs⟩:=exists_real_angle hu
  let k:ℤ:=⌊s-a⌋
  have hK:(k:ℝ)≤s-a:=Int.floor_le _
  have hK':s-a<(k:ℝ)+1:=Int.lt_floor_add_one _
  refine ⟨s-(k:ℝ),⟨by linarith,by linarith⟩,?_⟩
  simpa only [Int.cast_neg,sub_eq_add_neg] using (phaseAngle_add_int s (-k)).trans hs

lemma actual_unique_angle_one_turn {a x y:ℝ}(hx:x∈Ico a (a+1))(hy:y∈Ico a (a+1))
    (he:phaseAngle x=phaseAngle y):x=y:=by
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 he
  have hkL:(-1:ℝ)<(k:ℝ):=by linarith [hx.1,hy.2]
  have hkR:(k:ℝ)<1:=by linarith [hx.2,hy.1]
  have hkL':(-1:ℤ)<k:=by exact_mod_cast hkL
  have hkR':k<1:=by exact_mod_cast hkR
  have hk0:k=0:=by omega
  simpa [hk0] using hk

lemma phaseAngle_sub (x y:ℝ):phaseAngle (x-y)=phaseAngle x/phaseAngle y:=by
  have hy:phaseAngle y≠0:=norm_ne_zero_iff.1 ((norm_phaseAngle y).trans_ne one_ne_zero)
  apply (eq_div_iff hy).2
  rw [←phaseAngle_add,sub_add_cancel]

/-- Real circular distances of two actual true chart transfers
share the same ordered comparator relative to their common physical
anchor. Explicit phase quotient formulas avoid any orientation ambiguity. -/
theorem actual_shared_relative_circle_order {d:ℕ}(hd:2≤d)
    {a b A B:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (hA:A∈multibrotSet d)(hB:B∈multibrotSet d)
    {K L:Set ℂ}(hK:K⊆filledJuliaSet d a)(hL:L⊆filledJuliaSet d b)
    {J G:ℂ→ℂ}(hJ:IsHomeomorph J)(hG:IsHomeomorph G)
    (hImg:J '' K=filledJuliaSet d A)(hImG:G '' L=filledJuliaSet d B)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>G z/z) (cobounded ℂ) (𝓝 β))
    {ι:Type*}(u qa qb:ι→ℂ)(i₀:ι)
    (hu:Injective u)(hua:∀i,‖u i‖=1)
    (hqa:Injective qa)(hqb:Injective qb)
    (hqaN:∀i,‖qa i‖=1)(hqbN:∀i,‖qb i‖=1)
    (hLimA:∀i,Tendsto (fun t=>globalPhi d hd A
      (J (rayPt (fun p=>globalChi d hd p.1 p.2) a (u i) t))) (𝓝[>]0) (𝓝 (qa i)))
    (hLimB:∀i,Tendsto (fun t=>globalPhi d hd B
      (G (rayPt (fun p=>globalChi d hd p.1 p.2) b (u i) t))) (𝓝[>]0) (𝓝 (qb i))):
    ∃x y:ι→ℝ,(∀i,x i∈Ico (0:ℝ) 1)∧(∀i,y i∈Ico (0:ℝ) 1)∧
      (∀i,phaseAngle (x i)=qa i/qa i₀)∧(∀i,phaseAngle (y i)=qb i/qb i₀)∧
      (∀i j,x i<x j↔y i<y j):=by
  obtain ⟨a₀,ha₀⟩:=exists_real_angle (hua i₀)
  choose s hs hsu using fun i=>actual_angle_in_one_turn (hua i) a₀
  have hs0:s i₀=a₀:=actual_unique_angle_one_turn (hs i₀)
    ⟨le_rfl,lt_add_one _⟩ ((hsu i₀).trans ha₀.symm)
  have hsInj:Injective (fun i=>phaseAngle (s i)):=fun i j he=>hu ((hsu i).symm.trans (he.trans (hsu j)))
  have hSInj:Injective s:=fun i j he=>hsInj (congrArg phaseAngle he)
  obtain ⟨P,hP,hOrdP⟩:=actual_global_hybrid_circular_labels hd ha hA hK hJ hImg hα hInf s qa
    hsInj hqa hqaN (fun i=>by simpa only [hsu i] using hLimA i)
  obtain ⟨Q,hQ,hOrdQ⟩:=actual_global_hybrid_circular_labels hd hb hB hL hG hImG hβ hInG s qb
    hsInj hqb hqbN (fun i=>by simpa only [hsu i] using hLimB i)
  have hPOrd(i j:ι)(he:s i<s j):P i<P j:=(hOrdP i j he (by linarith [(hs i).1,(hs j).2])).1
  have hQOrd(i j:ι)(he:s i<s j):Q i<Q j:=(hOrdQ i j he (by linarith [(hs i).1,(hs j).2])).1
  have hPI(i j:ι):P i<P j↔s i<s j:=by
    constructor
    · intro he
      rcases lt_trichotomy (s i) (s j) with h|h|h
      · exact h
      · exact False.elim (he.ne (congrArg P (hSInj h)))
      · exact False.elim (he.not_gt (hPOrd _ _ h))
    · exact hPOrd i j
  have hQI(i j:ι):Q i<Q j↔s i<s j:=by
    constructor
    · intro he
      rcases lt_trichotomy (s i) (s j) with h|h|h
      · exact h
      · exact False.elim (he.ne (congrArg Q (hSInj h)))
      · exact False.elim (he.not_gt (hQOrd _ _ h))
    · exact hQOrd i j
  let x:ι→ℝ:=fun i=>P i-P i₀
  let y:ι→ℝ:=fun i=>Q i-Q i₀
  have hRange(i:ι)(F:ι→ℝ)(hF:∀j,s i₀<s j→s j<s i₀+1→F i₀<F j∧F j<F i₀+1):
      F i-F i₀∈Ico (0:ℝ) 1:=by
    by_cases he:i=i₀
    · subst i;simp
    have hh:s i₀<s i:=lt_of_le_of_ne (by rw [hs0];exact (hs i).1) (fun he'=>he (hSInj he'.symm))
    have h:=hF i hh (by rw [hs0];exact (hs i).2)
    exact ⟨sub_nonneg.2 h.1.le,by linarith [h.2]⟩
  refine ⟨x,y,fun i=>hRange i P (hOrdP i₀),fun i=>hRange i Q (hOrdQ i₀),?_,?_,?_⟩
  · intro i;change phaseAngle (P i-P i₀)=qa i/qa i₀;rw [phaseAngle_sub,hP,hP]
  · intro i;change phaseAngle (Q i-Q i₀)=qb i/qb i₀;rw [phaseAngle_sub,hQ,hQ]
  · intro i j
    change P i-P i₀<P j-P i₀↔Q i-Q i₀<Q j-Q i₀
    simp only [sub_lt_sub_iff_right]
    exact (hPI i j).trans (hQI i j).symm

end GeneralMultibrot.ActualAKLSRelativeCircleOrder

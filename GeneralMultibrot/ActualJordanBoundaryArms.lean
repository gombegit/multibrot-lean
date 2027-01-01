/-
Private Multibrot research development. A Jordan boundary cannot
contain more than two mutually disjoint landed arms at one point.
This local fact is independent of the external coordinate or degree,
and is the missing cardinal ingredient for counting true old gates.
-/
module
public import GeneralMultibrot.ActualJordanCrosscutCells

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
noncomputable section
namespace GeneralMultibrot.ActualJordanBoundaryArms
set_option maxHeartbeats 1200000

/-- The imaginary coordinate is one-to-one on the right semicircle. -/
theorem unit_right_im_injective {u v:ℂ} (hu:‖u‖=1) (hv:‖v‖=1)
    (hur:0<u.re) (hvr:0<v.re) (him:u.im=v.im) :u=v := by
  have hu2:Complex.normSq u=1:=by rw [Complex.normSq_eq_norm_sq,hu];norm_num
  have hv2:Complex.normSq v=1:=by rw [Complex.normSq_eq_norm_sq,hv];norm_num
  rw [Complex.normSq_apply] at hu2 hv2
  apply Complex.ext
  · rw [him] at hu2
    have he:u.re*u.re=v.re*v.re:=by nlinarith [hu2,hv2]
    have ee:(u.re-v.re)*(u.re+v.re)=0:=by nlinarith [he]
    rcases mul_eq_zero.mp ee with h|h
    · linarith
    · linarith
  · exact him

/-- A full Jordan curve can have at most two injective arcs through
one fixed endpoint if distinct arcs have no other intersection.
Proof: rotate its circle chart to the right semicircle near that
endpoint and use the two signs of the imaginary coordinate. -/
theorem jordan_boundary_arm_sign_injection {ι:Type*} {C:Set ℂ}
    (hC:TauCeti.IsJordanCurve C) {p:ℂ} (hp:p∈C) {q:ι→ℂ}
    (γ:∀i,Path p (q i)) (hγ:∀i,Injective (γ i))
    (hSub:∀i,range (γ i)⊆C)
    (hDis:∀i j,i≠j → range (γ i)∩range (γ j)⊆{p}) :
    ∃ s:ι→Bool,Injective s := by
  classical
  obtain ⟨e⟩:=TauCeti.isJordanCurve_iff.mp hC
  let a:ℂ:=(e ⟨p,hp⟩:Circle)
  have ha:‖a‖=1:=Circle.norm_coe _
  have ha0:a≠0:=norm_ne_zero_iff.mp (by rw [ha];norm_num)
  let pr:ℝ→I:=projIcc 0 1 zero_le_one
  let Q (i:ι)(t:ℝ):↥C:=⟨γ i (pr t),hSub i (mem_range_self _)⟩
  let F (i:ι)(t:ℝ):ℂ:=(e (Q i t):Circle)/a
  have hQc(i:ι):Continuous (Q i):=( (γ i).continuous.comp continuous_projIcc).subtype_mk _
  have hFc(i:ι):Continuous (F i):=(continuous_subtype_val.comp (e.continuous.comp (hQc i))).div_const a
  have hF0(i:ι):F i 0=1:=by
    have hQ0:Q i 0=⟨p,hp⟩:=Subtype.ext (by simp [Q,pr,projIcc_left,(γ i).source])
    change (e (Q i 0):ℂ)/a=1
    rw [hQ0];exact div_self ha0
  have hFn(i:ι)(t:ℝ):‖F i t‖=1:=by
    change ‖(e (Q i t):ℂ)/a‖=1
    rw [norm_div,Circle.norm_coe,ha,div_one]
  have hEq(i j:ι) (s t:ℝ) (h:F i s=F j t):γ i (pr s)=γ j (pr t):=by
    have hE:(e (Q i s):ℂ)=(e (Q j t):ℂ):=by
      calc
        (e (Q i s):ℂ)=F i s*a:=by
          change (e (Q i s):ℂ)=(e (Q i s):ℂ)/a*a
          rw [div_mul_cancel₀ _ ha0]
        _=F j t*a:=congrArg (fun z:ℂ=>z*a) h
        _=(e (Q j t):ℂ):=by
          change (e (Q j t):ℂ)/a*a=(e (Q j t):ℂ)
          rw [div_mul_cancel₀ _ ha0]
    exact congrArg Subtype.val (e.injective (Subtype.ext hE))
  have hSmall(i:ι):∃δ:ℝ,0<δ∧δ≤1∧∀t∈Icc 0 δ,0<(F i t).re:=by
    have h0:0<(F i 0).re:=by rw [hF0];norm_num
    obtain ⟨ε,hε,hBall⟩:=Metric.mem_nhds_iff.mp
      ((isOpen_lt continuous_const (continuous_re.comp (hFc i))).mem_nhds h0)
    let δ:ℝ:=min (ε/2) (1/2)
    have hδ:0<δ:=lt_min (by positivity) (by norm_num)
    refine ⟨δ,hδ,(min_le_right _ _).trans (by norm_num),?_⟩
    intro t ht
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  choose δ hδ hδ1 hRight using hSmall
  have hIm(i:ι):(F i (δ i)).im≠0:=by
    intro h
    have hE:F i (δ i)=F i 0:=unit_right_im_injective (hFn i _) (hFn i _)
      (hRight i _ (right_mem_Icc.mpr (hδ i).le)) (by rw [hF0];norm_num) (by rw [hF0];simpa using h)
    have hP:=hγ i (hEq i i _ _ hE)
    have hV:=congrArg Subtype.val hP
    change (pr (δ i):ℝ)=(pr 0:ℝ) at hV
    rw [show pr (δ i)=⟨δ i,⟨(hδ i).le,hδ1 i⟩⟩ from projIcc_of_mem _ ⟨(hδ i).le,hδ1 i⟩,
      show pr 0=0 from projIcc_left zero_le_one] at hV
    exact (hδ i).ne' hV
  let sign:ι→Bool:=fun i=>decide (0<(F i (δ i)).im)
  have hSign:Injective sign:=by
    intro i j hij
    by_contra hn
    have hPos:0<(F i (δ i)).im↔0<(F j (δ j)).im:=by
      by_cases hi:0<(F i (δ i)).im <;> by_cases hj:0<(F j (δ j)).im
      · simp [hi,hj]
      · simp [sign,hi,hj] at hij
      · simp [sign,hi,hj] at hij
      · simp [hi,hj]
    let xi:ℝ:=(F i (δ i)).im
    let xj:ℝ:=(F j (δ j)).im
    have hSame:∃ s:ℝ,s≠0∧s∈uIcc 0 xi∧s∈uIcc 0 xj:=by
      by_cases h:0<xi
      · have hj:0<xj:=hPos.mp h
        let s:ℝ:= min xi xj/2
        have hs:0<s:=div_pos (lt_min h hj) (by norm_num)
        refine ⟨s,hs.ne',?_,?_⟩
        · rw [uIcc_of_le h.le];exact ⟨hs.le,(show s≤min xi xj by dsimp [s];linarith [lt_min h hj]).trans (min_le_left _ _)⟩
        · rw [uIcc_of_le hj.le];exact ⟨hs.le,(show s≤min xi xj by dsimp [s];linarith [lt_min h hj]).trans (min_le_right _ _)⟩
      · have hi':xi<0:=lt_of_le_of_ne (le_of_not_gt h) (hIm i)
        have hj':xj<0:=lt_of_le_of_ne (le_of_not_gt (fun hj=>h (hPos.mpr hj))) (hIm j)
        let s:ℝ:=max xi xj/2
        have hs:s<0:=div_neg_of_neg_of_pos (max_lt hi' hj') (by norm_num)
        refine ⟨s,hs.ne,?_,?_⟩
        · rw [uIcc_of_ge hi'.le];exact ⟨(le_max_left xi xj).trans (show max xi xj≤s by dsimp [s];linarith [max_lt hi' hj']),hs.le⟩
        · rw [uIcc_of_ge hj'.le];exact ⟨(le_max_right xi xj).trans (show max xi xj≤s by dsimp [s];linarith [max_lt hi' hj']),hs.le⟩
    obtain ⟨s,hs,hi,hj⟩:=hSame
    have hPoint(k:ι) (hs':s∈uIcc 0 (F k (δ k)).im):∃t∈Icc 0 (δ k),(F k t).im=s:=by
      have hs'':s∈uIcc (F k 0).im (F k (δ k)).im:=by rw [hF0];simpa using hs'
      rcases le_total (F k 0).im (F k (δ k)).im with h|h
      · rw [uIcc_of_le h] at hs''
        exact intermediate_value_Icc (hδ k).le (continuous_im.comp (hFc k)).continuousOn hs''
      · rw [uIcc_of_ge h] at hs''
        exact intermediate_value_Icc' (hδ k).le (continuous_im.comp (hFc k)).continuousOn hs''
    obtain ⟨u,hu,huI⟩:=hPoint i hi
    obtain ⟨v,hv,hvI⟩:=hPoint j hj
    have he:F i u=F j v:=unit_right_im_injective (hFn i _) (hFn j _) (hRight i _ hu) (hRight j _ hv)
      (huI.trans hvI.symm)
    have he':γ i (pr u)=γ j (pr v):=hEq i j _ _ he
    have hp':γ i (pr u)=p:=hDis i j hn ⟨mem_range_self _,⟨pr v,he'.symm⟩⟩
    have hu0:pr u=0:=hγ i (hp'.trans (γ i).source.symm)
    have hval:=congrArg Subtype.val hu0
    change (pr u:ℝ)=0 at hval
    rw [show pr u=⟨u,⟨hu.1,hu.2.trans (hδ1 i)⟩⟩ from projIcc_of_mem _ ⟨hu.1,hu.2.trans (hδ1 i)⟩] at hval
    change u=0 at hval
    rw [hval,hF0] at huI
    exact hs (by simpa using huI.symm)
  exact ⟨sign,hSign⟩

theorem jordan_boundary_arms_at_most_two {ι:Type*} {C:Set ℂ}
    (hC:TauCeti.IsJordanCurve C) {p:ℂ} (hp:p∈C) {q:ι→ℂ}
    (γ:∀i,Path p (q i)) (hγ:∀i,Injective (γ i))
    (hSub:∀i,range (γ i)⊆C)
    (hDis:∀i j,i≠j → range (γ i)∩range (γ j)⊆{p}) : Nat.card ι≤2 := by
  obtain ⟨s,hs⟩:=jordan_boundary_arm_sign_injection hC hp γ hγ hSub hDis
  simpa using Nat.card_le_card_of_injective s hs

end GeneralMultibrot.ActualJordanBoundaryArms

/- Once the actual independent true E and the literal rank
auxiliary Eaux are available with their last access comparison,
the remaining full Side fields are DERIVED. In particular
tail holds by the single genuine coarse prefix mark and w
uses the actual recursive omega (not a separately chosen loop). -/
module
public import GeneralMultibrot.ActualB13ActualSideOmegaFromMetric
public import GeneralMultibrot.ActualB13CoarseChartTailGeometry
public import GeneralMultibrot.ActualB13SideWFromSharedTau
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 7000000
variable {d:ℕ}{hd:2≤d}{c:ℂ}{p:ℕ→ℕ}{l b:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l b δ)(S:ActualSideMetrics hd c p l r Λ R C δ)

theorem actual_side_coarse_only_prefix_mark (hr:1<r)(j i:ℕ)(hi:i<p (l*j)):
    ∀z:ℂ,‖S.χ j i z‖≤1→z∈finitePostcritical d c (p (l*j))→z=actualSideMark d c i:=by
  intro z hz hP
  obtain ⟨k,hk,he⟩:=actual_side_finite_mark_index hP
  by_cases h:k=i
  · simpa only[h] using he.symm
  · have H:‖S.χ j k z‖<r:=by rw[←he,S.zero j k hk,norm_zero];exact zero_lt_one.trans hr
    exact False.elim (hr.not_ge ((S.sib j k hk i hi h z H).trans hz))

include B

theorem actual_side_last_tail_in_parent (hr:1<r)(hΛ:r≤Λ)(j i:ℕ)(hi:i<p (l*j)):
    let η:=join (physicalChartRadial (S.χ j i) Λ)
      (join (S.σ j i) (fun t=>actualSideMark d c i+(((1-t)*S.ρ j i:ℝ):ℂ)))
    ∀t∈I₁,‖S.χ j i (η t)‖≤1:=by
  intro η t ht
  have hi':i<p (l*j+1):=hi.trans (B.mono (Nat.lt_succ_self _))
  have hΛp:0<Λ:=(zero_lt_one.trans hr).trans_le hΛ
  have hrInv:1/r<1:=(div_lt_one (zero_lt_one.trans hr)).2 hr
  have radial:=actual_chart_radial_bridge_path (S.χ j i) (hr.le.trans hΛ)
  have hRad:∀u∈I₁,‖S.χ j i (physicalChartRadial (S.χ j i) Λ u)‖≤1:=
    fun u hu=>(radial.2.1 hu).2
  have hG:∀u∈I₁,Λ*‖S.χ j i (S.σ j i u)‖<r:=by
    intro u hu
    have H:=(S.σ_pth j i hi').2.1 hu
    simpa only[actualSideChartLastPiece,mem_setOf_eq,Nat.mod_eq_of_lt hi] using H.1
  have hLast:∀u∈I₁,‖S.χ j i (actualSideMark d c i+(((1-u)*S.ρ j i:ℝ):ℂ))‖≤1:=by
    intro u hu
    let z:=actualSideMark d c i+(((1-u)*S.ρ j i:ℝ):ℂ)
    have hp:=S.ρ_pos j i hi'
    have hNorm:‖z-actualSideMark d c i‖=(1-u)*S.ρ j i:=by
      simp only [z,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 hu.2) hp.le)]
    have hSmall:‖z-actualSideMark d c i‖<r*S.ρ j i:=by
      rw[hNorm];exact mul_lt_mul_of_pos_right (by linarith[hu.1]) hp
    have H:=S.ρ_nest j i hi' z hSmall
    rw[Nat.mod_eq_of_lt hi] at H
    have H':‖S.χ j i z‖≤Λ*‖S.χ j i z‖:=
      le_mul_of_one_le_left (norm_nonneg _) (hr.le.trans hΛ)
    exact H'.trans (H.trans hrInv.le)
  exact actual_coarse_last_join_inside_chart hΛp hΛ hRad hG hLast t ht

theorem actual_side_tail_derived_from_last
    (hr:1<r)(hΛ:r≤Λ)
    (ω Eaux:ℕ→ℕ→ℝ→ℂ)
    (hω:∀j k,k<p (l*j+1)→FullPath ({z|1≤‖S.χ j (k%p (l*j)) z‖}∩(positivePostcritical d c)ᶜ)
      (actualSideStart hd c δ k) ((S.χ j (k%p (l*j))).symm 1) (ω j k))
    (hLast:∀j k,k<p (l*j+1)→Lnd (finitePostcritical d c (p (l*j+1)))ᶜ
      (join (ω j k)
        (join (physicalChartRadial (S.χ j (k%p (l*j))) Λ)
          (join (S.σ j k) (fun t=>actualSideMark d c k+(((1-t)*S.ρ j k:ℝ):ℂ))))) (Eaux j k)):
    ∀j i,i<p (l*j)→Lnd (finitePostcritical d c (p (l*j)))ᶜ
      (join (ω j i) (fun t=>(S.χ j i).symm ((1-t:ℝ):ℂ))) (Eaux j i):=by
  intro j i hi
  have hi':i<p (l*j+1):=hi.trans (B.mono (Nat.lt_succ_self _))
  have hSub:finitePostcritical d c (p (l*j))⊆finitePostcritical d c (p (l*j+1)):=
    image_mono (Icc_subset_Icc_right (B.mono.monotone (Nat.le_succ _)))
  have hTo:(positivePostcritical d c)ᶜ⊆(finitePostcritical d c (p (l*j)))ᶜ:=
    compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _)
  have hx:actualSideMark d c i∈finitePostcritical d c (p (l*j)):=by
    exact ⟨i+1,⟨by omega,by omega⟩,rfl⟩
  have W:=((hω j i hi').mono inter_subset_right).mono hTo
  rw[Nat.mod_eq_of_lt hi] at W
  have Rad:FullPath (finitePostcritical d c (p (l*j+1)))ᶜ
      ((S.χ j i).symm 1) ((S.χ j i).symm (1/(Λ:ℂ))) (physicalChartRadial (S.χ j i) Λ):=
    (actual_side_parent_radial_safe B S hr hΛ j i hi).mono
      (compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _))
  have σ:=actual_side_sigma_safe B S hr hΛ j i hi'
  rw[Nat.mod_eq_of_lt hi] at σ
  have ρ:=actual_side_round_mark_radius_safe S hr j i hi'
  have hσρ:=(σ.refl_class.cat (Lnd.refl ρ.1 ρ.2.1)
    (σ.2.2.2.trans ρ.2.2.1.symm)).left_path
  have σρ:LandedPath (finitePostcritical d c (p (l*j+1)))ᶜ
      ((S.χ j i).symm (1/(Λ:ℂ))) (actualSideMark d c i)
      (join (S.σ j i) (fun t=>actualSideMark d c i+(((1-t)*S.ρ j i:ℝ):ℂ))):=
    ⟨hσρ.1,hσρ.2.1,(join_zero _ _).trans σ.2.2.1,(join_one _ _).trans ρ.2.2.2⟩
  have hη:=(Rad.refl_class.cat (Lnd.refl σρ.1 σρ.2.1)
    (Rad.2.2.2.trans σρ.2.2.1.symm)).left_path
  have η:LandedPath (finitePostcritical d c (p (l*j+1)))ᶜ
      ((S.χ j i).symm 1) (actualSideMark d c i)
      (join (physicalChartRadial (S.χ j i) Λ)
        (join (S.σ j i) (fun t=>actualSideMark d c i+(((1-t)*S.ρ j i:ℝ):ℂ)))):=
    ⟨hη.1,hη.2.1,(join_zero _ _).trans Rad.2.2.1,(join_one _ _).trans σρ.2.2.2⟩
  have hLast':=hLast j i hi'
  rw[Nat.mod_eq_of_lt hi] at hLast'
  exact actual_coarse_tail_from_last_access hSub (S.χ j i) hx (S.zero j i hi)
    (actual_side_coarse_only_prefix_mark S hr j i hi) W η
    (actual_side_last_tail_in_parent B S hr hΛ j i hi) hLast'

theorem actual_general_side_from_actual_metric_and_last
    (hc:c∈multibrotSet d)(hr:1<r)(hΛ:r≤Λ)
    (Ω:ℕ→ℝ→ℂ)
    (hΩ:∀i<p 0,FullPath ({z:ℂ|∀v<p 0,1≤‖S.χ 0 v z‖}∩(positivePostcritical d c)ᶜ)
      (actualSideStart hd c δ i) ((S.χ 0 i).symm 1) (Ω i))
    (hShare:∀j k,k<p (l*(j+1)+1)→S.τ j k=S.τ j (k%p (l*(j+1))))
    (E Eaux:ℕ→ℕ→ℝ→ℂ)
    (hE_step:∀j k,k+1<p (l*j+1)→E j (k+1)=criticalIter d c∘E j k)
    (hE:∀j k,k<p (l*j+1)→LandedPath (finitePostcritical d c (p (l*j+1)))ᶜ
      (actualSideStart hd c δ k) (actualSideMark d c k) (E j k))
    (hAux:∀j k,k<p (l*j+1)→LandedPath (finitePostcritical d c (p (l*j+1)))ᶜ
      (actualSideStart hd c δ k) (actualSideMark d c k) (Eaux j k))
    (hLast:∀j k,k<p (l*j+1)→Lnd (finitePostcritical d c (p (l*j+1)))ᶜ
      (join (actualSideRecursiveOmega S Ω j k)
        (join (physicalChartRadial (S.χ j (k%p (l*j))) Λ)
          (join (S.σ j k) (fun t=>actualSideMark d c k+(((1-t)*S.ρ j k:ℝ):ℂ))))) (Eaux j k)):
    ∃U:ActualGeneralSide hd c p l r Λ R C δ,U.toActualSideMetrics=S∧U.E=E∧U.Eaux=Eaux∧
      U.ω=actualSideRecursiveOmega S Ω∧ActualSharedTau U∧ActualRootSharedLow U:=by
  obtain ⟨hω,hStep,hRootOutside,hRoot⟩:=actual_side_recursive_omega_fields B S hc hr hΛ Ω hΩ
  let ω:=actualSideRecursiveOmega S Ω
  let U:ActualGeneralSide hd c p l r Λ R C δ:={
    toActualSideMetrics:=S
    ω:=ω
    E:=E
    Eaux:=Eaux
    w:=fun j k k'=>join (ω j k) (reversePath (ω j k'))
    ω_pth:=hω
    root_ω_outside:=hRootOutside
    E_step:=hE_step
    E_pth:=hE
    Eaux_pth:=hAux
    step:=hStep
    loop:=by
      intro j k hk k' hk' he
      have A:=(hω j k hk).mono inter_subset_right
      have Z:=(hω j k' hk').mono inter_subset_right
      rw[←he] at Z
      exact (A.cat Z.reverse).refl_class
    tail:=actual_side_tail_derived_from_last B S hr hΛ ω Eaux hω hLast
    last:=hLast}
  refine ⟨U,rfl,rfl,rfl,rfl,hShare,?_⟩
  exact ⟨Ω,fun i hi=>(hΩ i hi).mono inter_subset_right,hRoot⟩

end GeneralMultibrot.ActualB14PieceQc

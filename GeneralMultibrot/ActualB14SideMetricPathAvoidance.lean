/-  Actual path safety needed for the general-degree PcEx
input. Derived from literal residue locations and the genuine
round-chart separations. No finite-branch class approximation. -/
module
public import GeneralMultibrot.ActualB14GeneralSideInterface
public import GeneralMultibrot.ActualB13PhysicalSideRegionAvoidance
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3800000
variable {d:ℕ}{hd:2≤d}{c:ℂ}{p:ℕ→ℕ}{l b:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l b δ)(S:ActualSideMetrics hd c p l r Λ R C δ)

include B in
lemma side_period_pos (n:ℕ):0<p n:=by
  have h:=B.mono.monotone (Nat.zero_le n)
  exact B.root.trans_le h

lemma actual_side_prefix_compl_mono {m n:ℕ}(h:m≤n):
    (finitePostcritical d c n)ᶜ⊆(finitePostcritical d c m)ᶜ:=compl_subset_compl.2 (image_mono (Icc_subset_Icc_right h))

lemma actual_side_finite_mark_index {N:ℕ}{z:ℂ}(hz:z∈finitePostcritical d c N):
    ∃k:ℕ,k<N∧actualSideMark d c k=z:=by
  obtain ⟨k,hk,rfl⟩:=hz
  change 1 ≤ k ∧ k ≤ N at hk
  exact ⟨k-1,by omega,by rw[actualSideMark,show k-1+1=k by omega]⟩

include B
lemma actual_side_positive_census (j:ℕ):∀z∈positivePostcritical d c,
    ∃i:Fin (p (l*j)),Λ*‖S.χ j i z‖≤1/r:=by
  rintro z ⟨k,rfl⟩
  exact ⟨⟨k%p (l*j),Nat.mod_lt _ (side_period_pos B _)⟩,S.orb j k⟩

theorem actual_side_parent_radial_safe (hr:1<r)(hΛ:r≤Λ)(j i:ℕ)(hi:i<p (l*j)):
    FullPath (positivePostcritical d c)ᶜ ((S.χ j i).symm 1) ((S.χ j i).symm (1/(Λ:ℂ)))
      (physicalChartRadial (S.χ j i) Λ):=by
  have hΛ1:1≤Λ:=hr.le.trans hΛ
  have G:=actual_chart_radial_bridge_path (S.χ j i) hΛ1
  have h1:1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  have hsub:{z:ℂ|1≤Λ*‖S.χ j i z‖∧‖S.χ j i z‖≤1}⊆(positivePostcritical d c)ᶜ:=by
    intro z hz
    exact actual_chart_ring_avoids_all_marks (fun k:Fin (p (l*j))=>S.χ j k) hr hΛ
      (fun a b hne=>S.sib j a a.2 b b.2 (fun h=>hne (Fin.ext h)))
      (actual_side_positive_census B S j) ⟨i,hi⟩ (h1.trans_le hz.1) (hz.2.trans_lt hr)
  simpa only[Complex.ofReal_div,Complex.ofReal_one] using G.mono hsub

theorem actual_side_tau_safe (hr:1<r)(hΛ:r≤Λ)(j k:ℕ)(hk:k<p (l*(j+1)+1)):
    FullPath (positivePostcritical d c)ᶜ ((S.χ j (k%p (l*j))).symm (1/(Λ:ℂ)))
      ((S.χ (j+1) (k%p (l*(j+1)))).symm 1) (S.τ j k):=by
  let loc:Fin (p (l*(j+1)))→Fin (p (l*j)):=fun i=>⟨i%p (l*j),Nat.mod_lt _ (side_period_pos B _)⟩
  have hsub:actualSideChartChildPiece p l S.χ r Λ j (k%p (l*j))⊆(positivePostcritical d c)ᶜ:=by
    intro z hz
    exact actual_chart_child_piece_avoids_all_marks (fun i:Fin (p (l*j))=>S.χ j i)
      (fun i:Fin (p (l*(j+1)))=>S.χ (j+1) i) loc hr hΛ
      (fun a b hne=>S.sib j a a.2 b b.2 (fun h=>hne (Fin.ext h)))
      (fun i z hz=>S.nest j i i.2 z hz) (actual_side_positive_census B S (j+1))
      ⟨k%p (l*j),Nat.mod_lt _ (side_period_pos B _)⟩ hz.1
      (fun i h=>hz.2 i i.2 (congrArg Fin.val h))
  exact (S.τ_pth j k hk).mono hsub

/-- The actual terminal small-piece path avoids every chosen
finite mark, not just the marks in its own hole. -/
theorem actual_side_sigma_safe (hr:1<r)(hΛ:r≤Λ)(j k:ℕ)(hk:k<p (l*j+1)):
    FullPath (finitePostcritical d c (p (l*j+1)))ᶜ ((S.χ j (k%p (l*j))).symm (1/(Λ:ℂ)))
      (actualSideMark d c k+(S.ρ j k:ℂ)) (S.σ j k):=by
  have hΛ1:1≤Λ:=hr.le.trans hΛ
  have hr1:1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  have hsub:actualSideChartLastPiece d c p l S.χ S.ρ r Λ j (k%p (l*j))⊆(finitePostcritical d c (p (l*j+1)))ᶜ:=by
    intro z hz hBad
    obtain ⟨i,hi,he⟩:=actual_side_finite_mark_index (z:=z) hBad
    by_cases hEq:i%p (l*j)=k%p (l*j)
    · have h:=hz.2 i hi hEq
      rw[he,sub_self,norm_zero] at h
      have hp:=S.ρ_pos j i hi
      exact (not_lt_of_ge (div_nonneg hp.le (zero_lt_one.trans hr).le)) h
    · have hχ:‖S.χ j (i%p (l*j)) z‖<r:=((le_mul_of_one_le_left (norm_nonneg _) hΛ1).trans (he ▸ S.orb j i)).trans_lt (hr1.trans hr)
      have hBad:=S.sib j _ (Nat.mod_lt _ (side_period_pos B _)) _ (Nat.mod_lt _ (side_period_pos B _)) hEq z hχ
      exact (not_le_of_gt ((le_mul_of_one_le_left (norm_nonneg _) hΛ1).trans_lt hz.1)) hBad
  exact (S.σ_pth j k hk).mono hsub

omit B
theorem actual_side_child_radius_safe (hr:1<r)(hΛ:r≤Λ)(j i:ℕ)(hi:i<p (l*j)):
    LandedPath (finitePostcritical d c (p (l*j)))ᶜ ((S.χ j i).symm 1) (actualSideMark d c i)
      (fun t=>(S.χ j i).symm ((1-t:ℝ):ℂ)):=by
  have hΛ1:1≤Λ:=hr.le.trans hΛ
  have hr1:1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
  refine ⟨(S.χ j i).symm.continuous.comp_continuousOn (by fun_prop),?_,by simp,?_⟩
  · intro t ht hBad
    let z:ℂ:=(S.χ j i).symm ((1-t:ℝ):ℂ)
    have hZ:‖S.χ j i z‖=1-t:=by
      dsimp only [z]
      rw [Homeomorph.apply_symm_apply,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.2 ht.2.le)]
    obtain ⟨k,hk,he⟩:=actual_side_finite_mark_index (z:=z) hBad
    by_cases hEq:k=i
    · subst k
      have hZero:S.χ j i z=0:=he ▸ S.zero j i hi
      rw[hZero,norm_zero] at hZ
      linarith[ht.2]
    · have hK:‖S.χ j k z‖<r:=by rw[←he,S.zero j k hk,norm_zero];exact zero_lt_one.trans hr
      have hBad:=S.sib j k hk i hi hEq z hK
      rw[hZ] at hBad
      linarith[ht.1]
  · simp only[sub_self,Complex.ofReal_zero]
    rw[←S.zero j i hi,(S.χ j i).symm_apply_apply]

theorem actual_side_round_mark_radius_safe (hr:1<r)(j k:ℕ)(hk:k<p (l*j+1)):
    LandedPath (finitePostcritical d c (p (l*j+1)))ᶜ (actualSideMark d c k+(S.ρ j k:ℂ))
      (actualSideMark d c k) (fun t=>actualSideMark d c k+(((1-t)*S.ρ j k:ℝ):ℂ)):=by
  have hp:=S.ρ_pos j k hk
  refine ⟨by fun_prop,?_,by simp,by simp⟩
  intro t ht hBad
  let z:=actualSideMark d c k+(((1-t)*S.ρ j k:ℝ):ℂ)
  have hZ:‖z-actualSideMark d c k‖=(1-t)*S.ρ j k:=by
    dsimp only [z]
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 ht.2.le) hp.le)]
  obtain ⟨i,hi,he⟩:=actual_side_finite_mark_index (z:=z) hBad
  by_cases hEq:i=k
  · subst i
    rw[←he,sub_self,norm_zero] at hZ
    exact (mul_pos (sub_pos.2 ht.2) hp).ne' hZ.symm
  · have hi':‖z-actualSideMark d c k‖<r*S.ρ j k:=by
      rw[hZ]
      exact mul_lt_mul_of_pos_right (by linarith[ht.1]) hp
    have hBad:=S.ρ_sib j k hk i hi (Ne.symm hEq) z hi'
    rw[←he,sub_self,norm_zero] at hBad
    have hpos:0<r*S.ρ j i:=mul_pos (zero_lt_one.trans hr) (S.ρ_pos j i hi)
    linarith

end GeneralMultibrot.ActualB14PieceQc

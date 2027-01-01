/-  Exact PcEx class comparison from the actual Side+CMP record.
For every physical child the same F compares the real parent arm,
τ and child's radial mark. For the last piece, every mark has its
physical σ and round radius. The actual w loop calibrates ONE
common outer access for each parent piece. -/
module
public import GeneralMultibrot.ActualB14SideMetricPathAvoidance
public import GeneralMultibrot.ActualB14PieceQcPcExArmInputs
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4500000
variable {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l Bnd:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l Bnd δ)(S:ActualGeneralSide hd a p l r Λ R C δ)(T:ActualGeneralSide hd b p l r Λ R C δ)

lemma actual_F_maps_finite_prefix_compl (F:ℂ≃ₜℂ){N:ℕ}
    (hF:∀k<N,F (actualSideMark d a k)=actualSideMark d b k):
    MapsTo F (finitePostcritical d a N)ᶜ (finitePostcritical d b N)ᶜ:=by
  intro z hz hBad
  obtain ⟨i,hi,he⟩:=actual_side_finite_mark_index hBad
  have hx:actualSideMark d a i=z:=F.injective ((hF i hi).trans he)
  exact hz ⟨i+1,⟨by omega,by omega⟩,hx⟩

lemma actual_side_omega_positive_full {c:ℂ}(U:ActualGeneralSide hd c p l r Λ R C δ)
    {j k:ℕ}(hk:k<p (l*j+1)):
    FullPath (positivePostcritical d c)ᶜ (actualSideStart hd c δ k)
      ((U.χ j (k%p (l*j))).symm 1) (U.ω j k):=(U.ω_pth j k hk).mono inter_subset_right

include B
lemma actual_side_high_positive_full {c:ℂ}(hc:c∈multibrotSet d)(j k:ℕ):
    FullPath (positivePostcritical d c)ᶜ (actualSideStart hd c δ k)
      (actualSideStart hd c δ (actualSideParent p l j k)) (actualSideHigh hd c δ p l j k):=by
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hPos:∀k:ℕ,δ≤(d:ℝ)^k*δ:=fun k=>by
    calc δ=1*δ:=by ring
      _≤(d:ℝ)^k*δ:=mul_le_mul_of_nonneg_right (one_le_pow₀ hd1) B.δpos.le
  exact (actual_high_join_path hd hc B.δpos (s:=((d:ℝ)^k*δ,0))
    (e:=((d:ℝ)^(actualSideParent p l j k)*δ,0)) (hPos k) (hPos _)).mono inter_subset_right

lemma actual_side_high_pair_eq (F:ℂ≃ₜℂ)
    (hF:∀t≥δ,∀A:ℝ,F (directPhysicalStrip hd a (t,A))=directPhysicalStrip hd b (t,A))(j k:ℕ):
    EqOn (F∘actualSideHigh hd a δ p l j k) (actualSideHigh hd b δ p l j k) (Icc 0 1):=by
  intro t ht
  unfold actualSideHigh actualDirectHighAccessBridge
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hPos:∀k:ℕ,δ≤(d:ℝ)^k*δ:=fun k=>by
    calc δ=1*δ:=by ring
      _≤(d:ℝ)^k*δ:=mul_le_mul_of_nonneg_right (one_le_pow₀ hd1) B.δpos.le
  apply hF
  have h1:=mul_le_mul_of_nonneg_left (hPos k) (sub_nonneg.2 ht.2)
  have h2:=mul_le_mul_of_nonneg_left (hPos (actualSideParent p l j k)) ht.1
  linarith

/-- Intermediate piece: one representative for each actual
physical child, indexed k<p(l*(j+1)). -/
theorem actual_side_middle_pcEx_comparison (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (hr:1<r)(hΛ:r≤Λ)(F:ℂ≃ₜℂ)(J j k:ℕ)(hj:j+1≤J)(hk:k<p (l*(j+1)))
    (hOuter:∀t≥δ,∀A:ℝ,F (directPhysicalStrip hd a (t,A))=directPhysicalStrip hd b (t,A))
    (hMark:∀k<p (l*J+1),F (actualSideMark d a k)=actualSideMark d b k)
    (hE:Lnd (finitePostcritical d b (p (l*(j+1)+1)))ᶜ (F∘S.Eaux (j+1) k) (T.Eaux (j+1) k))
    (hW: Lnd (finitePostcritical d b (p (l*J+1)))ᶜ
      (F∘S.w j (k%p (l*j)) (actualSideParent p l j k))
      (T.w j (k%p (l*j)) (actualSideParent p l j k))):
    Lnd (finitePostcritical d b (p (l*(j+1))))ᶜ
      (F∘join (join (S.ω j (k%p (l*j))) (physicalChartRadial (S.χ j (k%p (l*j))) Λ))
        (join (S.τ j k) (fun t=>(S.χ (j+1) k).symm ((1-t:ℝ):ℂ))))
      (join (join (T.ω j (k%p (l*j))) (physicalChartRadial (T.χ j (k%p (l*j))) Λ))
        (join (T.τ j k) (fun t=>(T.χ (j+1) k).symm ((1-t:ℝ):ℂ)))):=by
  let M:=p (l*(j+1))
  let i:=k%p (l*j)
  let e:=actualSideParent p l j k
  have hM:p (l*(j+1))≤p (l*J+1):=B.mono.monotone ((Nat.mul_le_mul_left l hj).trans (Nat.le_succ _))
  have hM':p (l*(j+1))≤p (l*(j+1)+1):=B.mono.monotone (Nat.le_succ _)
  have hk':k<p (l*(j+1)+1):=hk.trans_le hM'
  have hi:i<p (l*j):=Nat.mod_lt _ (side_period_pos B _)
  have hi':i<p (l*j+1):=hi.trans_le (B.mono.monotone (Nat.le_succ _))
  have he:e<p (l*j+1)∧e%p (l*j)=i:=B.parent j k hk'
  have hFmap:=actual_F_maps_finite_prefix_compl (N:=M) F (fun k hk=>hMark k (hk.trans_le hM))
  have ma:(positivePostcritical d a)ᶜ⊆(finitePostcritical d a M)ᶜ:=compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _)
  have mb:(positivePostcritical d b)ᶜ⊆(finitePostcritical d b M)ᶜ:=compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _)
  have hΩa:= (actual_side_omega_positive_full S he.1).mono ma
  have hΩb:= (actual_side_omega_positive_full T he.1).mono mb
  have hΩ₀a:= (actual_side_omega_positive_full S hi').mono ma
  have hΩ₀b:= (actual_side_omega_positive_full T hi').mono mb
  have hRa:=(actual_side_parent_radial_safe B S.toActualSideMetrics hr hΛ j i hi).mono ma
  have hRb:=(actual_side_parent_radial_safe B T.toActualSideMetrics hr hΛ j i hi).mono mb
  have hTa:=(actual_side_tau_safe B S.toActualSideMetrics hr hΛ j k hk').mono ma
  have hTb:=(actual_side_tau_safe B T.toActualSideMetrics hr hΛ j k hk').mono mb
  have hNa:=(actual_side_omega_positive_full S hk').mono ma
  have hNb:=(actual_side_omega_positive_full T hk').mono mb
  have hZa:=actual_side_child_radius_safe S.toActualSideMetrics hr hΛ (j+1) k hk
  have hZb:=actual_side_child_radius_safe T.toActualSideMetrics hr hΛ (j+1) k hk
  rw[he.2] at hΩa hΩb
  rw[Nat.mod_eq_of_lt hi] at hΩ₀a hΩ₀b
  rw[Nat.mod_eq_of_lt hk] at hTa hTb hNa hNb
  have hW':Lnd (finitePostcritical d b M)ᶜ (F∘join (S.ω j i) (reversePath (S.ω j e)))
      (join (T.ω j i) (reversePath (T.ω j e))):=by
    have hWa:=S.loop j i hi' e he.1 ((Nat.mod_eq_of_lt hi).trans he.2.symm)
    have hWb:=T.loop j i hi' e he.1 ((Nat.mod_eq_of_lt hi).trans he.2.symm)
    exact ((hWa.mono ma).comp F.continuous hFmap).trans ((hW.mono (actual_side_prefix_compl_mono hM)).trans (hWb.mono mb).symm)
  have hChain:=actual_metric_step_cmp_drop_high F.continuous hFmap
    ((actual_side_high_positive_full B ha j k).mono ma) hΩa hRa hTa hZa hNa
    ((actual_side_high_positive_full B hb j k).mono mb) hΩb hRb hTb hZb hNb
    ((S.step j k hk').mono ma) ((T.step j k hk').mono mb) (S.tail (j+1) k hk) (T.tail (j+1) k hk)
    (actual_side_high_pair_eq B F hOuter j k) (hE.mono (actual_side_prefix_compl_mono hM'))
  exact actual_pcEx_common_outer_arm_class F.continuous hFmap hΩ₀a hΩa hRa hTa hZa hΩ₀b hΩb hRb hTb hZb hW' hChain

/-- Last piece: one actual small round hole for every mark. -/
theorem actual_side_last_pcEx_comparison (hr:1<r)(hΛ:r≤Λ)(F:ℂ≃ₜℂ)(j k:ℕ)(hk:k<p (l*j+1))
    (hMark:∀k<p (l*j+1),F (actualSideMark d a k)=actualSideMark d b k)
    (hE:Lnd (finitePostcritical d b (p (l*j+1)))ᶜ (F∘S.Eaux j k) (T.Eaux j k))
    (hW:Lnd (finitePostcritical d b (p (l*j+1)))ᶜ (F∘S.w j (k%p (l*j)) k) (T.w j (k%p (l*j)) k)):
    Lnd (finitePostcritical d b (p (l*j+1)))ᶜ
      (F∘join (join (S.ω j (k%p (l*j))) (physicalChartRadial (S.χ j (k%p (l*j))) Λ))
        (join (S.σ j k) (fun t=>actualSideMark d a k+(((1-t)*S.ρ j k:ℝ):ℂ))))
      (join (join (T.ω j (k%p (l*j))) (physicalChartRadial (T.χ j (k%p (l*j))) Λ))
        (join (T.σ j k) (fun t=>actualSideMark d b k+(((1-t)*T.ρ j k:ℝ):ℂ)))):=by
  let M:=p (l*j+1)
  let i:=k%p (l*j)
  have hi:i<p (l*j):=Nat.mod_lt _ (side_period_pos B _)
  have hi':i<M:=hi.trans_le (B.mono.monotone (Nat.le_succ _))
  have hFmap:=actual_F_maps_finite_prefix_compl F hMark
  have ma:(positivePostcritical d a)ᶜ⊆(finitePostcritical d a M)ᶜ:=compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _)
  have mb:(positivePostcritical d b)ᶜ⊆(finitePostcritical d b M)ᶜ:=compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _)
  have hΩa:=(actual_side_omega_positive_full S hk).mono ma
  have hΩb:=(actual_side_omega_positive_full T hk).mono mb
  have hΩ₀a:=(actual_side_omega_positive_full S hi').mono ma
  have hΩ₀b:=(actual_side_omega_positive_full T hi').mono mb
  rw[Nat.mod_eq_of_lt hi] at hΩ₀a hΩ₀b
  have hRa:=(actual_side_parent_radial_safe B S.toActualSideMetrics hr hΛ j i hi).mono ma
  have hRb:=(actual_side_parent_radial_safe B T.toActualSideMetrics hr hΛ j i hi).mono mb
  have hTa:=actual_side_sigma_safe B S.toActualSideMetrics hr hΛ j k hk
  have hTb:=actual_side_sigma_safe B T.toActualSideMetrics hr hΛ j k hk
  have hZa:=actual_side_round_mark_radius_safe S.toActualSideMetrics hr j k hk
  have hZb:=actual_side_round_mark_radius_safe T.toActualSideMetrics hr j k hk
  have hWa:=S.loop j i hi' k hk (Nat.mod_eq_of_lt hi)
  have hWb:=T.loop j i hi' k hk (Nat.mod_eq_of_lt hi)
  have hW':Lnd (finitePostcritical d b M)ᶜ (F∘join (S.ω j i) (reversePath (S.ω j k)))
      (join (T.ω j i) (reversePath (T.ω j k))):=
    ((hWa.mono ma).comp F.continuous hFmap).trans (hW.trans (hWb.mono mb).symm)
  exact actual_pcEx_common_terminal_sigma_class F.continuous hFmap hΩ₀a hΩa hRa hTa hZa hΩ₀b hΩb hRb hTb hZb hW'
    (S.last j k hk) (T.last j k hk) hE

end GeneralMultibrot.ActualB14PieceQc

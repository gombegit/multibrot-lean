/- Cofinal extension of THE SAME actual registered exterior
reference arm. Every extension is along its original high ray,
and the one F matches the extension pointwise. All original
landed access classes are preserved by exact prefix algebra. -/
module
public import GeneralMultibrot.ActualB14PcExActualMarkedPathAssembly
public import GeneralMultibrot.ActualB13ChooseOuterReferencePoint
public import GeneralMultibrot.ActualB14SideNestedPhysicalRegion
public import GeneralMultibrot.ActualB14SidePhysicalRoundAtlases
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualB14PieceQc
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 4200000

private theorem path_mono {O V:Set ℂ}{a b:ℂ}{f:ℝ→ℂ}
    (F:FullPath O a b f)(h:O⊆V):FullPath V a b f:=⟨F.1,F.2.1.mono_right h,F.2.2⟩
private theorem prefix_landed {O:Set ℂ}{a b c:ℂ}{f g:ℝ→ℂ}
    (F:FullPath O a b f)(G:LandedPath O b c g):LandedPath O a c (join f g):=by
  refine ⟨join_continuous F.1 G.1 (F.2.2.2.trans G.2.2.1.symm),?_,
    (join_zero _ _).trans F.2.2.1,(join_one _ _).trans G.2.2.2⟩
  intro t ht
  by_cases h:t≤1/2
  · rw[GeneralMultibrot.ActualB13LandedPathClass.join,if_pos h];exact F.2.1 ⟨by linarith[ht.1],by linarith⟩
  · rw[GeneralMultibrot.ActualB13LandedPathClass.join,if_neg h];exact G.2.1 ⟨by linarith,by linarith[ht.2]⟩

/-- Same-ray extension works in arbitrary actual charts, once
the high branch is known to lie in their genuine exterior side. -/
theorem actual_PcEx_extend_registered_high_reference
    {ι:Type*}{r:ℝ}(P Q:RoundAtlas ι r)(hr:1<r)
    (F:ℂ≃ₜℂ)(hFm:MapsTo F (PcExPunctured P) (PcExPunctured Q))
    (τ τ':ι→ℝ→ℂ)
    (hτ:∀i,FullPath (pieDomain P.A P.B r) (PcExRim P none) (PcExRim P (some i)) (τ i))
    (hτ':∀i,FullPath (pieDomain Q.A Q.B r) (PcExRim Q none) (PcExRim Q (some i)) (τ' i))
    (h h':ℝ→ℂ)(u:ℝ)(hC:ContinuousOn h (Ici u))(hC':ContinuousOn h' (Ici u))
    (hH:∀t≥u,h t∈PcExActualPeripheral P none)
    (hH':∀t≥u,h' t∈PcExActualPeripheral Q none)
    (hEq:∀t≥u,F (h t)=h' t)
    (hFar:Tendsto (fun t=>‖h t‖) atTop atTop)
    (ω ω':ℝ→ℂ)
    (hω:FullPath (PcExActualPeripheral P none) (h u) (PcExRim P none) ω)
    (hω':FullPath (PcExActualPeripheral Q none) (h' u) (PcExRim Q none) ω')
    (hCmp:∀i,Lnd (PcExPunctured Q)
      (F∘join ω (join (τ i) (PcExRadial P i)))
      (join ω' (join (τ' i) (PcExRadial Q i)))):
    PcExExteriorAccessExtension P Q F τ τ':=by
  intro R hR
  obtain ⟨v,hv⟩:=eventually_atTop.1 (hFar.eventually_ge_atTop R)
  let t₀:=max (u+1) v
  have ht:u≤t₀:=(le_of_lt (lt_add_one u)).trans (le_max_left _ _)
  have hnorm:R≤‖h t₀‖:=hv t₀ (le_max_right _ _)
  let s:ℝ→ℝ:=fun t=>(1-t)*t₀+t*u
  have hsc:Continuous s:=by dsimp[s];fun_prop
  have hs:MapsTo s I₁ (Ici u):=by
    intro t ht'
    change u≤(1-t)*t₀+t*u
    nlinarith[mul_nonneg (sub_nonneg.2 ht'.2) (sub_nonneg.2 ht)]
  have hs0:s 0=t₀:=by simp[s]
  have hs1:s 1=u:=by simp[s]
  let η:=h∘s
  let η':=h'∘s
  have hη:FullPath (PcExActualPeripheral P none) (h t₀) (h u) η:=
    ⟨hC.comp hsc.continuousOn hs,fun t ht'=>hH _ (hs ht'),
      by simp[η,hs0],by simp[η,hs1]⟩
  have hη':FullPath (PcExActualPeripheral Q none) (h' t₀) (h' u) η':=
    ⟨hC'.comp hsc.continuousOn hs,fun t ht'=>hH' _ (hs ht'),
      by simp[η',hs0],by simp[η',hs1]⟩
  let Ω:=join η ω
  let Ω':=join η' ω'
  refine ⟨h t₀,h' t₀,Ω,Ω',hnorm,hEq _ ht,hη.cat hω,hη'.cat hω',?_⟩
  intro i
  have hPer:=actual_peripheral_in_punctured P hr
  have hPer':=actual_peripheral_in_punctured Q hr
  have hRad:=actual_PcEx_radial_landed P i
  have hRad':=actual_PcEx_radial_landed Q i
  have hR:LandedPath (PcExPunctured P) (PcExRim P (some i)) (PcExMark P i) (PcExRadial P i):=
    ⟨hRad.1,hRad.2.1.mono_right (hPer (some i)),hRad.2.2⟩
  have hR':LandedPath (PcExPunctured Q) (PcExRim Q (some i)) (PcExMark Q i) (PcExRadial Q i):=
    ⟨hRad'.1,hRad'.2.1.mono_right (hPer' (some i)),hRad'.2.2⟩
  have hτr:=prefix_landed (path_mono (hτ i) (actual_PcEx_piece_in_punctured P hr)) hR
  have hτr':=prefix_landed (path_mono (hτ' i) (actual_PcEx_piece_in_punctured Q hr)) hR'
  have hA:=(actual_landed_concat_assoc (path_mono hη (hPer none)) (path_mono hω (hPer none)) hτr).comp F.continuous hFm
  have hB:=actual_landed_concat_assoc (path_mono hη' (hPer' none)) (path_mono hω' (hPer' none)) hτr'
  have hLeft:Lnd (PcExPunctured Q) (F∘η) η':=
    ((path_mono hη (hPer none)).refl_class.comp F.continuous hFm).congr (fun _ _=>rfl)
      (fun t ht'=>hEq _ (hs ht'))
  have hCompat:(F∘η) 1=(F∘join ω (join (τ i) (PcExRadial P i))) 0:=by
    simp only[Function.comp_apply,join_zero,hη.2.2.2,hω.2.2.1]
  have hMiddle:=hLeft.cat (hCmp i) hCompat
  have hMiddle':Lnd (PcExPunctured Q) (F∘join η (join ω (join (τ i) (PcExRadial P i))))
      (join η' (join ω' (join (τ' i) (PcExRadial Q i)))):=by
    apply hMiddle.congr ?_ (fun _ _=>rfl)
    intro t ht'
    by_cases he:t≤1/2
    · simp only[GeneralMultibrot.ActualB13LandedPathClass.join,if_pos he,Function.comp_apply]
    · simp only[GeneralMultibrot.ActualB13LandedPathClass.join,if_neg he,Function.comp_apply]
  exact hA.trans (hMiddle'.trans hB.symm)

open GeneralMultibrot.ActualNormalizedFilledEnd
/-- The high ray is outside every physical Side collar at every
coarse depth, using only root and actual ancestor nesting. -/
theorem actual_side_high_outside_all_coarse_collars
    {d:ℕ}{hd:2≤d}{c:ℂ}{p:ℕ→ℕ}{l b:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l b δ)(S:ActualSideMetrics hd c p l r Λ R C δ)
    (hc:c∈multibrotSet d)(hr:1<r)(hΛ:r≤Λ)(j i:ℕ)(hi:i<p (l*j))
    {t:ℝ}(ht:δ≤t)(A:ℝ):
    r≤‖S.χ j i (directPhysicalStrip hd c (t,A))‖:=by
  let z:=directPhysicalStrip hd c (t,A)
  by_contra! hz
  have h:greenPotential d c z<δ:=by
    by_cases hj:j=0
    · subst j
      exact S.root i (by simpa only[Nat.mul_zero] using hi) z hz
    · have hAnc:=actual_side_ancestor_from_unscaled B S hr hΛ (show 0<j by omega) hi hz
      rw[Nat.mul_zero] at hAnc
      exact S.root (i%p 0) (Nat.mod_lt _ B.root) z (hAnc.trans hr)
  have he:greenPotential d c z=t:=directPhysicalStrip_green hd hc (B.δpos.trans_le ht)
  rw[he] at h
  exact h.not_ge ht

/-- The actual scaled outer atlas sees the same literal high
Böttcher ray (with its fixed angle). This instantiates the
abstract cofinal reference extension for either Side piece. -/
theorem actual_PcEx_extend_literal_Side_high_ray
    {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l bound:ℕ}{r Λ R C δ:ℝ}{ι:Type*}
    (B:ActualSideCombinatorics p l bound δ)
    (S:ActualSideMetrics hd a p l r Λ R C δ)(T:ActualSideMetrics hd b p l r Λ R C δ)
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)(hr:1<r)(hΛ:r≤Λ)
    (P Q:RoundAtlas ι r)(j i:ℕ)(hi:i<p (l*j))
    (hA:∀z:ℂ,‖P.A z‖=Λ*‖S.χ j i z‖)
    (hA':∀z:ℂ,‖Q.A z‖=Λ*‖T.χ j i z‖)
    (F:ℂ≃ₜℂ)(hFm:MapsTo F (PcExPunctured P) (PcExPunctured Q))
    (hExt:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (τ τ':ι→ℝ→ℂ)
    (hτ:∀i,FullPath (pieDomain P.A P.B r) (PcExRim P none) (PcExRim P (some i)) (τ i))
    (hτ':∀i,FullPath (pieDomain Q.A Q.B r) (PcExRim Q none) (PcExRim Q (some i)) (τ' i))
    {u:ℝ}(hu:δ≤u)(θ:ℝ)(ω ω':ℝ→ℂ)
    (hω:FullPath (PcExActualPeripheral P none) (directPhysicalStrip hd a (u,θ)) (PcExRim P none) ω)
    (hω':FullPath (PcExActualPeripheral Q none) (directPhysicalStrip hd b (u,θ)) (PcExRim Q none) ω')
    (hCmp:∀i,Lnd (PcExPunctured Q)
      (F∘join ω (join (τ i) (PcExRadial P i)))
      (join ω' (join (τ' i) (PcExRadial Q i)))):
    PcExExteriorAccessExtension P Q F τ τ':=by
  let h:ℝ→ℂ:=fun t=>directPhysicalStrip hd a (t,θ)
  let h':ℝ→ℂ:=fun t=>directPhysicalStrip hd b (t,θ)
  have hc:ContinuousOn h (Ici u):=(continuousOn_directPhysicalStrip hd ha).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>B.δpos.trans_le (hu.trans ht))
  have hc':ContinuousOn h' (Ici u):=(continuousOn_directPhysicalStrip hd hb).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>B.δpos.trans_le (hu.trans ht))
  have hH:∀t≥u,h t∈PcExActualPeripheral P none:=by
    intro t ht
    change 1≤‖P.A (h t)‖
    rw[hA]
    have h:=actual_side_high_outside_all_coarse_collars B S ha hr hΛ j i hi (hu.trans ht) θ
    have hΛ1:1≤Λ:=hr.le.trans hΛ
    exact (hr.le.trans h).trans (le_mul_of_one_le_left (norm_nonneg _) hΛ1)
  have hH':∀t≥u,h' t∈PcExActualPeripheral Q none:=by
    intro t ht
    change 1≤‖Q.A (h' t)‖
    rw[hA']
    have h:=actual_side_high_outside_all_coarse_collars B T hb hr hΛ j i hi (hu.trans ht) θ
    have hΛ1:1≤Λ:=hr.le.trans hΛ
    exact (hr.le.trans h).trans (le_mul_of_one_le_left (norm_nonneg _) hΛ1)
  exact actual_PcEx_extend_registered_high_reference P Q hr F hFm τ τ' hτ hτ' h h' u hc hc' hH hH'
    (fun t ht=>hExt t (hu.trans ht) θ) (tendsto_norm_atTop_iff_cobounded.2 (actual_high_ray_cobounded hd ha θ))
    ω ω' hω hω' hCmp

end GeneralMultibrot.ActualB14PieceQc

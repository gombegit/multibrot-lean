/- A single literal physical ball for BOTH earlier depths.
The old B ring and old target ring are chosen ONCE on this
common domain; each depth has its own new E ring. Any prescribed
bounded original Fat host and reference-path ranges are absorbed
before choosing the radius. -/
module
public import GeneralMultibrot.ActualDLH4CommonAmbientRings
public import GeneralMultibrot.ActualMovingFilledHull
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Domain
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex Metric Bornology
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
set_option maxHeartbeats 3400000

theorem actual_H4_common_two_depth_ambient_rings
    {YR₀ KR₀ YR₁ KR₁ YT KT YA₀ KA₀ YA₁ KA₁ B E₀ E₁ Extra:Set ℂ}
    (R₀:FilledEnd YR₀ KR₀)(R₁:FilledEnd YR₁ KR₁)(T:FilledEnd YT KT)
    (A₀:FilledEnd YA₀ KA₀)(A₁:FilledEnd YA₁ KA₁)
    (hR₀:IsBounded YR₀∧IsBounded KR₀)(hR₁:IsBounded YR₁∧IsBounded KR₁)
    (hT:IsBounded YT∧IsBounded KT)(hA₀:IsBounded YA₀∧IsBounded KA₀)
    (hA₁:IsBounded YA₁∧IsBounded KA₁)(hExtra:IsBounded Extra)
    (hBT:B⊆KT)(hER₀:E₀⊆KR₀)(hER₁:E₁⊆KR₁)
    (hBc:IsCompact B)(hBp:IsPreconnected B)(hBf:IsPreconnected Bᶜ)(hBn:B.Nontrivial)
    (hE₀c:IsCompact E₀)(hE₀p:IsPreconnected E₀)(hE₀f:IsPreconnected E₀ᶜ)(hE₀n:E₀.Nontrivial)
    (hE₁c:IsCompact E₁)(hE₁p:IsPreconnected E₁)(hE₁f:IsPreconnected E₁ᶜ)(hE₁n:E₁.Nontrivial):
    ∃V:Set ℂ,TauCeti.IsJordanDomain V∧IsOpen V∧IsBounded V∧IsPreconnected Vᶜ∧
      (YR₀∪KR₀)⊆V∧(YR₁∪KR₁)⊆V∧(YT∪KT)⊆V∧
      (YA₀∪KA₀)⊆V∧(YA₁∪KA₁)⊆V∧Extra⊆V∧
      Nonempty (RingCoordinates V B)∧Nonempty (RingCoordinates V E₀)∧Nonempty (RingCoordinates V E₁)∧
      Nonempty (RingCoordinates T.D (T.H ''B))∧
      Nonempty (RingCoordinates R₀.D (R₀.H ''E₀))∧
      Nonempty (RingCoordinates R₁.D (R₁.H ''E₁)):=by
  let U:=(YR₀∪KR₀)∪(YR₁∪KR₁)∪(YT∪KT)∪(YA₀∪KA₀)∪(YA₁∪KA₁)∪Extra
  have hU:IsBounded U:=(((((hR₀.1.union hR₀.2).union (hR₁.1.union hR₁.2)).union
    (hT.1.union hT.2)).union (hA₀.1.union hA₀.2)).union (hA₁.1.union hA₁.2)).union hExtra
  obtain ⟨r,hr⟩:=isBounded_iff_forall_norm_le.1 hU
  let q:=max 1 (r+1)
  have hq:0<q:=(show (0:ℝ)<1 by norm_num).trans_le (le_max_left _ _)
  let V:=ball (0:ℂ) q
  have hUV:U⊆V:=by
    intro z hz
    change dist z 0<q
    rw[dist_zero_right]
    exact (hr z hz).trans_lt ((show r<r+1 by linarith).trans_le (le_max_right _ _))
  have hR₀V:(YR₀∪KR₀)⊆V:=fun z hz=>hUV (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz)))))
  have hR₁V:(YR₁∪KR₁)⊆V:=fun z hz=>hUV (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))
  have hTV:(YT∪KT)⊆V:=fun z hz=>hUV (Or.inl (Or.inl (Or.inl (Or.inr hz))))
  have hA₀V:(YA₀∪KA₀)⊆V:=fun z hz=>hUV (Or.inl (Or.inl (Or.inr hz)))
  have hA₁V:(YA₁∪KA₁)⊆V:=fun z hz=>hUV (Or.inl (Or.inr hz))
  have hExtraV:Extra⊆V:=fun z hz=>hUV (Or.inr hz)
  have hVo:IsOpen V:=isOpen_ball
  have hVs:IsSimplyConnected V:=(convex_ball _ _).isSimplyConnected ⟨0,mem_ball_self hq⟩
  have hVb:IsBounded V:=isBounded_ball
  have hVf:IsPreconnected Vᶜ:=GeneralMultibrot.ActualMovingFilledHull.compl_ball_preconnected hq
  have ring {Y K C:Set ℂ}(A:FilledEnd Y K)(hCK:C⊆K)
      (hCc:IsCompact C)(hCp:IsPreconnected C)(hCf:IsPreconnected Cᶜ)(hCn:C.Nontrivial):
      Nonempty (RingCoordinates A.D (A.H ''C)):=by
    have hCD:A.H ''C⊆A.D:=(image_mono (hCK.trans A.KV)).trans A.HV
    have hC'f:IsPreconnected (A.H ''C)ᶜ:=by
      rw[←A.H.image_compl]
      exact hCf.image _ A.H.continuous.continuousOn
    exact actual_ring_coordinates_exists A.Dopen A.Dsimply A.Dbounded
      (hCc.image A.H.continuous) (hCp.image _ A.H.continuous.continuousOn) hC'f (hCn.image A.H.injective) hCD
  exact ⟨V,TauCeti.isJordanDomain_ball 0 hq,hVo,hVb,hVf,hR₀V,hR₁V,hTV,hA₀V,hA₁V,hExtraV,
    actual_ring_coordinates_exists hVo hVs hVb hBc hBp hBf hBn (hBT.trans (fun z hz=>hTV (Or.inr hz))),
    actual_ring_coordinates_exists hVo hVs hVb hE₀c hE₀p hE₀f hE₀n (hER₀.trans (fun z hz=>hR₀V (Or.inr hz))),
    actual_ring_coordinates_exists hVo hVs hVb hE₁c hE₁p hE₁f hE₁n (hER₁.trans (fun z hz=>hR₁V (Or.inr hz))),
    ring T hBT hBc hBp hBf hBn,
    ring R₀ hER₀ hE₀c hE₀p hE₀f hE₀n,
    ring R₁ hER₁ hE₁c hE₁p hE₁f hE₁n⟩

end GeneralMultibrot.ActualDLRealAttachment

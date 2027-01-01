/- Common original-plane bounded physical ball and the two
auxiliary canonical sewn rings. The already chosen physical
earlier Aold/Anew are not reselected. -/
module
public import GeneralMultibrot.ActualDLH4ProjectedNativeRingPacket
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false

theorem actual_H4_common_ambient_rings
    {YR KR YT KT YA KA B E:Set ℂ}
    (R:FilledEnd YR KR)(T:FilledEnd YT KT)(A:FilledEnd YA KA)
    (hYR:Bornology.IsBounded YR)(hKR:Bornology.IsBounded KR)(hYT:Bornology.IsBounded YT)(hKT:Bornology.IsBounded KT)
    (hYA:Bornology.IsBounded YA)(hKA:Bornology.IsBounded KA)
    (hBT:B⊆KT)(hER:E⊆KR)
    (hBc:IsCompact B)(hBp:IsPreconnected B)(hBf:IsPreconnected Bᶜ)(hBn:B.Nontrivial)
    (hEc:IsCompact E)(hEp:IsPreconnected E)(hEf:IsPreconnected Eᶜ)(hEn:E.Nontrivial):
    ∃V:Set ℂ,YR⊆V∧KR⊆V∧YT⊆V∧KT⊆V∧YA⊆V∧KA⊆V∧
      Nonempty (RingCoordinates V B)∧Nonempty (RingCoordinates V E)∧
      Nonempty (RingCoordinates T.D (T.H ''B))∧Nonempty (RingCoordinates R.D (R.H ''E)):=by
  let U:=YR∪KR∪YT∪KT∪YA∪KA
  have hU:Bornology.IsBounded U:=((((hYR.union hKR).union hYT).union hKT).union hYA).union hKA
  obtain ⟨r,hr⟩:=isBounded_iff_forall_norm_le.1 hU
  let q:=max 1 (r+1)
  have hq:0<q:=(show (0:ℝ)<1 by norm_num).trans_le (le_max_left _ _)
  let V:=ball (0:ℂ) q
  have hUV:U⊆V:=by
    intro z hz
    change dist z 0<q
    rw [dist_zero_right]
    exact (hr z hz).trans_lt ((show r<r+1 by linarith).trans_le (le_max_right _ _))
  have hYRV:YR⊆V:=fun z hz=>hUV (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz)))))
  have hKRV:KR⊆V:=fun z hz=>hUV (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))
  have hYTV:YT⊆V:=fun z hz=>hUV (Or.inl (Or.inl (Or.inl (Or.inr hz))))
  have hKTV:KT⊆V:=fun z hz=>hUV (Or.inl (Or.inl (Or.inr hz)))
  have hYAV:YA⊆V:=fun z hz=>hUV (Or.inl (Or.inr hz))
  have hKAV:KA⊆V:=fun z hz=>hUV (Or.inr hz)
  have hVo:IsOpen V:=isOpen_ball
  have hVs:IsSimplyConnected V:=(convex_ball _ _).isSimplyConnected ⟨0,mem_ball_self hq⟩
  have hVb:Bornology.IsBounded V:=isBounded_ball
  have hTB:T.H ''B⊆T.D:=(image_mono (hBT.trans T.KV)).trans T.HV
  have hRE:R.H ''E⊆R.D:=(image_mono (hER.trans R.KV)).trans R.HV
  have hTBf:IsPreconnected (T.H ''B)ᶜ:=by
    rw [←T.H.image_compl]
    exact hBf.image _ T.H.continuous.continuousOn
  have hREf:IsPreconnected (R.H ''E)ᶜ:=by
    rw [←R.H.image_compl]
    exact hEf.image _ R.H.continuous.continuousOn
  exact ⟨V,hYRV,hKRV,hYTV,hKTV,hYAV,hKAV,
    actual_ring_coordinates_exists hVo hVs hVb hBc hBp hBf hBn (hBT.trans hKTV),
    actual_ring_coordinates_exists hVo hVs hVb hEc hEp hEf hEn (hER.trans hKRV),
    actual_ring_coordinates_exists T.Dopen T.Dsimply T.Dbounded
      (hBc.image T.H.continuous) (hBp.image _ T.H.continuous.continuousOn) hTBf (hBn.image T.H.injective) hTB,
    actual_ring_coordinates_exists R.Dopen R.Dsimply R.Dbounded
      (hEc.image R.H.continuous) (hEp.image _ R.H.continuous.continuousOn) hREf (hEn.image R.H.injective) hRE⟩

end GeneralMultibrot.ActualDLRealAttachment

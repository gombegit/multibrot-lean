/-
Private general-degree Multibrot. Exact lower-end neighborhood filter
in the actual filled annular chart, from the full original AF collar,
its actual low insertion and exact physical projection. The low
identification is two-sided, not merely a pointwise limit.
-/
module
public import GeneralMultibrot.ActualUniversalEndFilledChart

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
noncomputable section
namespace GeneralMultibrot.ActualFilledEndFilter
set_option maxHeartbeats 1000000

theorem actual_filled_lower_filter {K Y C D V:Set ℂ}{φ θ P Q J:ℂ→ℂ}{H:ℂ≃ₜℂ}
    {h y:ℝ}(hy:0<y)(hyh:y<h)
    (U:UniversalEnd Y (𝓝ˢ K) θ P h)
    (hHC:H '' K=C)(hKV:K⊆V)(hVo:IsOpen V)
    (hQH:EqOn (Q∘H) id V)
    (hJb:BijOn J (roundAnnulus h) (D\C))
    (hRel:∀z∈verticalStrip h,Q (J (annularExp z))=P (I*z))
    (hJLow:∀z∈verticalStrip y,J (annularExp z)=H (P (I*z))):
    (∀O∈𝓝ˢ C,∃ε>0,∀z∈verticalStrip h,z.re<ε→J (annularExp z)∈O)∧
    (∀t>0,∃O∈𝓝ˢ C,O∩(D\C)⊆(J∘annularExp) '' verticalStrip (min t h)):=by
  constructor
  · intro O hO
    have hHO:H ⁻¹' O∈𝓝ˢ K:=by
      rw [mem_nhdsSet_iff_forall]
      intro p hp
      have hpC:H p∈C:=hHC ▸ mem_image_of_mem H hp
      exact H.continuous.continuousAt (mem_nhdsSet_iff_forall.mp hO _ hpC)
    obtain ⟨δ,hδ,hP⟩:=U.af.low (H ⁻¹' O) hHO
    refine ⟨min δ y,lt_min hδ hy,fun z hz hzδ=>?_⟩
    have hzY:z∈verticalStrip y:=⟨hz.1,hzδ.trans_le (min_le_right _ _)⟩
    have hzP:(I*z).im<δ:=by simpa using hzδ.trans_le (min_le_left _ _)
    rw [hJLow z hzY]
    exact hP (I*z) (rotate_to_horizontal hz) hzP
  · intro t ht
    let b:=min t y
    have hb:0<b:=lt_min ht hy
    have hby:b≤y:=min_le_right _ _
    have hbh:b<h:=hby.trans_lt hyh
    obtain ⟨O,hO,hSub⟩:=U.onto b hb
    let W:=H '' (O∩V)
    have hW:W∈𝓝ˢ C:=by
      obtain ⟨O',hO'o,hKO',hO'O⟩:=mem_nhdsSet_iff_exists.mp hO
      refine mem_nhdsSet_iff_exists.mpr ⟨H '' (O'∩V),H.isOpenMap _ (hO'o.inter hVo),?_,?_⟩
      · rw [←hHC]
        exact image_mono (fun z hz=>⟨hKO' hz,hKV hz⟩)
      · exact image_mono (fun z hz=>⟨hO'O hz.1,hz.2⟩)
    refine ⟨W,hW,?_⟩
    rintro w ⟨⟨x,hx,rfl⟩,hxD⟩
    have hxY:x∈Y:=by
      obtain ⟨u,hu,he⟩:=hJb.surjOn hxD
      obtain ⟨z,hz,rfl⟩:u∈annularExp '' verticalStrip h:=by rwa [annularExp_image]
      have hQ:=congrArg Q he
      change Q (J (annularExp z))=Q (H x) at hQ
      rw [hRel z hz,show Q (H x)=x from hQH hx.2] at hQ
      exact hQ ▸ U.af.maps (rotate_to_horizontal hz)
    obtain ⟨s,hs,he⟩:=hSub ⟨hx.1,hxY⟩
    have hs':s∈S b:=⟨hs.1,hs.2.trans_le (min_le_left _ _)⟩
    let z:ℂ:=-I*s
    have hz:z∈verticalStrip b:=rotate_to_vertical hs'
    have hzY:z∈verticalStrip y:=⟨hz.1,hz.2.trans_le hby⟩
    have hzmin:z∈verticalStrip (min t h):=⟨hz.1,lt_min
      (hz.2.trans_le (min_le_left _ _)) (hz.2.trans hbh)⟩
    refine ⟨z,hzmin,?_⟩
    rw [Function.comp_apply,hJLow z hzY]
    congr 1
    rw [show I*z=s by dsimp [z];linear_combination (-s)*I_sq]
    exact he

/-- Exact physical obstacle exclusion on the actual filled source.
An arbitrary union of physical disjoint fine islands outside the
actual exterior Y has precisely the designated lifted K as preimage
inside this filled chart, as soon as it contains K. -/
theorem actual_exact_filled_obstacle_preimage {K Y C D:Set ℂ}{P Q J:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (A:AF Y N P h)(hCD:C⊆D)(hQC:BijOn Q C K)
    (hJb:BijOn J (roundAnnulus h) (D\C))
    (hRel:∀z∈verticalStrip h,Q (J (annularExp z))=P (I*z)):
    MapsTo Q (D\C) Y∧SurjOn Q (D\C) Y∧
      (∀ B:Set ℂ,K⊆B→Disjoint Y B→D∩Q ⁻¹' B=C):=by
  have hMap:MapsTo Q (D\C) Y:=by
    intro w hw
    obtain ⟨u,hu,rfl⟩:=hJb.surjOn hw
    obtain ⟨z,hz,rfl⟩:u∈annularExp '' verticalStrip h:=by rwa [annularExp_image]
    rw [hRel z hz]
    exact A.maps (rotate_to_horizontal hz)
  have hSurj:SurjOn Q (D\C) Y:=by
    intro w hw
    obtain ⟨z,hz,rfl⟩:=A.surj w hw
    let v:ℂ:=-I*z
    have hv:v∈verticalStrip h:=rotate_to_vertical hz
    refine ⟨J (annularExp v),hJb.mapsTo (annularExp_maps hv),?_⟩
    rw [hRel v hv,show I*v=z by dsimp [v];linear_combination (-z)*I_sq]
  refine ⟨hMap,hSurj,fun B hKB hDis=>?_⟩
  ext w
  constructor
  · intro hw
    by_contra hn
    exact Set.disjoint_left.mp hDis (hMap ⟨hw.1,hn⟩) hw.2
  · exact fun hw=>⟨hCD hw,hKB (hQC.mapsTo hw)⟩

end GeneralMultibrot.ActualFilledEndFilter

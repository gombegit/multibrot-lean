/- Exact half-funnel identification in the actual general-degree
filled end. The full projection may be many-to-one beyond the
half-funnel, but the entire truncated chart is conformally identical
to the actual physical Jordan collar. -/
module
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.ActualPrimitiveFixedHeightCollar
public import GeneralMultibrot.ActualFilledBaseProjection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_filled_half_projection {Y K:Set ℂ}(A:FilledEnd Y K)
    {ι:Type}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y F P h)(i:ι)(hP:P i=A.P)(hh:h i=A.h)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nonempty)(hY:Y⊆Kᶜ)
    {y:ℝ}(hy:0<y)(hyh:y<A.h/2):
    let D₀:=A.C∪(A.J∘annularExp) '' verticalStrip y
    let V₀:=K∪A.P '' S y
    IsOpen D₀ ∧ TauCeti.IsJordanDomain V₀ ∧ D₀⊆A.D ∧
      BijOn A.Q D₀ V₀ ∧
      ∃ E:ℂ→ℂ,DifferentiableOn ℂ E V₀ ∧ BijOn E V₀ D₀ ∧
        (∀z∈D₀,E (A.Q z)=z) ∧ (∀w∈V₀,A.Q (E w)=w) ∧ EqOn E A.H K:=by
  dsimp only
  let D₀:=A.C∪(A.J∘annularExp) '' verticalStrip y
  let V₀:=K∪A.P '' S y
  have hhh:0<A.h:=A.U.af.h_pos
  have hyh':y<A.h:=hyh.trans (half_lt_self hhh)
  have hSub:verticalStrip y⊆verticalStrip A.h:=fun z hz=>⟨hz.1,hz.2.trans hyh'⟩
  have hPSub:S y⊆S A.h:=S_mono hyh'.le
  have hYstrip:MapsTo A.P (S y) Y:=A.U.af.maps.mono_left hPSub
  have hDm:MapsTo (A.J∘annularExp) (verticalStrip y) (A.D\A.C):=
    fun z hz=>A.Jbij.mapsTo (annularExp_maps (hSub hz))
  have hDD:D₀⊆A.D:=by
    rintro w (hw|⟨z,hz,rfl⟩)
    · exact A.CD hw
    · exact (hDm hz).1
  have hRingOpen:IsOpen ((A.J∘annularExp) '' verticalStrip y):=by
    rw [image_comp,annularExp_image]
    have hRound:roundAnnulus y⊆roundAnnulus A.h:=fun w hw=>⟨hw.1,
      hw.2.trans (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hyh' Real.two_pi_pos))⟩
    apply isOpen_iff_mem_nhds.2
    rintro _ ⟨w,hw,rfl⟩
    have hDer:=ProperExterior.deriv_ne_zero_of_injOn (roundAnnulus_open A.h) A.Jdiff A.Jbij.injOn (hRound hw)
    have hStrict:=(A.Jdiff.analyticAt ((roundAnnulus_open A.h).mem_nhds (hRound hw))).hasStrictDerivAt
    rw [←hStrict.map_nhds_eq hDer]
    exact image_mem_map ((roundAnnulus_open y).mem_nhds hw)
  have hD₀o:IsOpen D₀:=by
    apply isOpen_iff_mem_nhds.2
    intro w hw
    rcases hw with hw|hw
    · obtain ⟨O,hO,hLow⟩:=A.onto y hy
      have ho:O∈𝓝 w:=mem_nhdsSet_iff_forall.mp hO _ hw
      have hDo:A.D∈𝓝 w:=A.Dopen.mem_nhds (A.CD hw)
      apply mem_of_superset (inter_mem ho hDo)
      intro z hz
      by_cases hC:z∈A.C
      · exact Or.inl hC
      · have hz':z∈(A.J∘annularExp) '' verticalStrip (min y A.h):=hLow ⟨hz.1,hz.2,hC⟩
        have hMin:verticalStrip (min y A.h)⊆verticalStrip y:=fun t ht=>⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
        exact Or.inr ((image_mono hMin) hz')
    · exact mem_of_superset (hRingOpen.mem_nhds hw) subset_union_right
  have hFib:∀z∈S y,∀w∈S y,A.P z=A.P w→∃n:ℤ,w=z+n:=by
    intro z hz w hw he
    apply actual_sys_half_fibers H i
    · rw [hh];exact ⟨hz.1,hz.2.trans hyh⟩
    · rw [hh];exact ⟨hw.1,hw.2.trans hyh⟩
    · simpa [hP] using he
  have hVJ:TauCeti.IsJordanDomain V₀:=by
    have hU:UniversalEnd Y (𝓝ˢ K) A.θ (P i) (h i):=by rw [hP,hh];exact A.U
    obtain ⟨W,J,hEq,_,_⟩:=actual_sys_funnel_at H i hK hKc hKn hY A.ext hU hy (by rwa [hh])
    have he:W=V₀:=by rw [hEq,hP]
    exact he ▸ J
  have hQb:BijOn A.Q D₀ V₀:=by
    refine ⟨?_,?_,?_⟩
    · rintro w (hw|⟨z,hz,rfl⟩)
      · exact Or.inl (A.Qcap.mapsTo hw)
      · exact Or.inr ⟨I*z,rotate_to_horizontal hz,(A.Jproj z (hSub hz)).symm⟩
    · intro u hu v hv he
      rcases hu with hu|⟨z,hz,rfl⟩
      · rcases hv with hv|⟨w,hw,rfl⟩
        · exact A.Qcap.injOn hu hv he
        · exact (hY (A.exterior (hDm hw)) (he ▸ A.Qcap.mapsTo hu)).elim
      · rcases hv with hv|⟨w,hw,rfl⟩
        · exact (hY (A.exterior (hDm hz)) (he.symm ▸ A.Qcap.mapsTo hv)).elim
        · have he':A.P (I*z)=A.P (I*w):=by
            rw [←A.Jproj z (hSub hz),←A.Jproj w (hSub hw)]
            exact he
          obtain ⟨n,hn⟩:=hFib _ (rotate_to_horizontal hz) _ (rotate_to_horizontal hw) he'
          have hShift:w=z+((-n:ℤ):ℂ)*I:=by
            push_cast
            linear_combination (-I)*hn+(w-z)*I_sq
          change A.J (annularExp z)=A.J (annularExp w)
          rw [hShift,strip_period_int (fun z _=>annularExp_period z) hz (-n)]
    · rintro w (hw|⟨z,hz,rfl⟩)
      · obtain ⟨v,hv,hve⟩:=A.Qcap.surjOn hw
        exact ⟨v,Or.inl hv,hve⟩
      · refine ⟨A.J (annularExp (-I*z)),Or.inr ⟨-I*z,rotate_to_vertical hz,rfl⟩,?_⟩
        rw [A.Jproj _ (hSub (rotate_to_vertical hz))]
        congr 1
        linear_combination (-z)*I_sq
  let E:=invFunOn A.Q D₀
  have hEd:DifferentiableOn ℂ E V₀:=by
    rw [←hQb.image_eq]
    exact DifferentiableOn.invFunOn (A.Qdiff.mono hDD) hD₀o hQb.injOn
  have hEb:BijOn E V₀ D₀:=hQb.symm hQb.invOn_invFunOn.symm
  have hLeft:∀z∈D₀,E (A.Q z)=z:=hQb.injOn.leftInvOn_invFunOn
  have hRight:∀w∈V₀,A.Q (E w)=w:=hQb.surjOn.rightInvOn_invFunOn
  refine ⟨hD₀o,hVJ,hDD,hQb,E,hEd,hEb,hLeft,hRight,?_⟩
  intro w hw
  have hwC:A.H w∈A.C:=A.HC ▸ mem_image_of_mem A.H hw
  calc
    E w=E (A.Q (A.H w)):=congrArg E (show A.Q (A.H w)=w from A.QH (A.KV hw)).symm
    _=A.H w:=hLeft _ (Or.inl hwC)

end GeneralMultibrot.ActualNormalizedFilledEnd

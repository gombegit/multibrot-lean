/- Actual arbitrary prescribed host access can replace a radial
tail of a chosen canonical star representative. The true one-hole
host cover pins the tail endpoint to the existing selected lift;
its precise real initial mark is transported, while the physical
path and its parameter are unchanged. No Julia local connectivity
or star-winding assumption. -/
module
public import GeneralMultibrot.ActualDLH4TerminalSameLine
public import GeneralMultibrot.CanonicalActualAvoidingClassCompletion

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2100000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Exact actual host tail to a specified point of an existing
one-hole cover. Starting at a prescribed physical accessible
contact, the genuine initial ordinary phase is retained and
the correct deck is recovered from the prescribed terminal lift. -/
theorem actual_H4_host_tail_to_mark {U K Y:Set ℂ}{N:Filter ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {Q:ℂ→ℂ}{h:ℝ}(H:AF Y N Q h)(E:EndTransport A.P Q id A.h h)
    {p:ℂ}{w:ℂ}(hw:w∈S A.h)(Γ:Path p (A.P w))(hp:p∈K)
    (hΓ:∀t:I,0<t→Γ t∈U\K){q:ℂ}(hq:‖q‖=1)
    (hPhase:Tendsto (A.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 q)):
    ∃x:ℝ,RA.axisPhase x=q∧∃α:Path (E.k x:ℂ) (E.T w),
      ∀t:I,0<t→α t∈S h∧Q (α t)=Γ t:=by
  obtain ⟨x,hx⟩:=RA.axisPhase_onto_sphere hq
  have Γm:MapsTo Γ.extend Ipar (U\K):=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact hΓ _ ht.1
  obtain ⟨ζ,ζc,ζm,ζP,ζL⟩:=actual_fine_gap_lift_from_ordinary_mark A.exteriorPair (hU.sdiff hK.isClosed)
    (fun _ hz=>hz.2) A.chart.af RA x Γ.continuous_extend.continuousOn Γm (hx.symm ▸ hPhase)
  let r:ℝ→ℝ:=fun t=>1-t
  have rc:Continuous r:=continuous_const.sub continuous_id
  have rm:MapsTo r Ipar Ipar:=fun t ht=>⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have r0:Tendsto r (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [r] using rc.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_lt_self _ ht
  have r1:Tendsto r (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [r] using (rc.continuousAt (x:=(1:ℝ))).tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  have hΓ1:Tendsto Γ.extend (𝓝[<] (1:ℝ)) (𝓝 (A.P w)):=by
    simpa using (Γ.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  obtain ⟨v,hv,hV,hvL⟩:=actual_AF_interior_start_limit (hU.sdiff hK.isClosed) A.chart.af
    (Γ.continuous_extend.continuousOn.comp rc.continuousOn rm) (ζc.comp rc.continuousOn rm)
    (ζm.comp rm) (fun t ht=>ζP _ (rm ht)) (A.chart.af.maps hw) (hΓ1.comp r0)
  have ζ1:Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 v):=by
    apply (hvL.comp r1).congr
    intro t;change ζ (1-(1-t))=ζ t;congr 1;ring
  obtain ⟨n,hn⟩:=A.fibers v hv w hw hV
  let ξ:ℝ→ℂ:=fun t=>ζ t+(n:ℂ)
  have ξc:ContinuousOn ξ Ipar:=ζc.add continuousOn_const
  have ξm:MapsTo ξ Ipar (S A.h):=fun t ht=>add_mem (ζm ht) n
  have ξP:∀t∈Ipar,A.P (ξ t)=Γ.extend t:=fun t ht=>(A.chart.af.per (ζm ht) n).trans (ζP _ ht)
  have ξ0:Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝[S A.h] ((x+(n:ℝ)):ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (ζL.mono_right nhdsWithin_le_nhds).add_const (n:ℂ)
    · exact (show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ipar from Ioo_mem_nhdsGT one_pos).mono ξm
  have ξ1:Tendsto ξ (𝓝[<] (1:ℝ)) (𝓝 w):=hn.symm ▸ ζ1.add_const (n:ℂ)
  let η:=E.T∘ξ
  have ηc:ContinuousOn η Ipar:=E.d.continuousOn.comp ξc ξm
  have η0:Tendsto η (𝓝[>] (0:ℝ)) (𝓝 (E.k (x+n):ℂ)):=(E.low (x+(n:ℝ))).comp (by simpa only [Complex.ofReal_add,Complex.ofReal_intCast] using ξ0)
  have η1:Tendsto η (𝓝[<] (1:ℝ)) (𝓝 (E.T w)):=
    (E.d.continuousOn.continuousAt ((GeneralMultibrot.CanonicalQuadCore.isOpen_S _).mem_nhds hw)).tendsto.comp ξ1
  let α:=Path.ofContinuousOnIoo one_pos ηc η0 η1
  refine ⟨x+n, (RA.axisPhase_fibers.mpr ⟨n,rfl⟩).symm.trans hx,α,?_⟩
  intro t ht
  rcases lt_or_eq_of_le t.2.2 with ht1|ht1
  · have he:α t=η (t:ℝ):=by
      have h:=Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from one_pos) ηc η0 η1 (show t∈Ioo (0:I) 1 from ⟨ht,ht1⟩)
      simpa [α,AffineMap.lineMap_apply_ring] using h
    rw [he]
    refine ⟨E.m (ξm ⟨ht,ht1⟩),?_⟩
    rw [show Q (η (t:ℝ))=id (A.P (ξ (t:ℝ))) from E.c _ (ξm ⟨ht,ht1⟩),id_eq,ξP _ ⟨ht,ht1⟩,Path.extend_apply _ t.2]
  · have ht':t=1:=Subtype.ext ht1
    subst t
    simpa [α,E.c _ hw] using And.intro (E.m hw) (E.c _ hw)

end GeneralMultibrot.ActualDLRealAttachment

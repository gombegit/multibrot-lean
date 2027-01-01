/- A true free segment between finite physical island contacts becomes
an actual proper path of the punctured surface. End tails in the
genuine canonical strips follow from physical continuity and true
compact exhaustion, not from an assumed combinatorial label. This
applies to the literal thin source and also its projected target. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkProperPath
public import GeneralMultibrot.ActualPrimitiveThinSourceHoles
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.ActualPrimitiveMarkProperPath
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitivePhysicalGapPaths
set_option maxHeartbeats 3200000
local notation "I"=>unitInterval

def toClosed (t:J):I:=⟨t.1,t.2.1.le,t.2.2.le⟩
lemma toClosed_cont:Continuous toClosed:=continuous_subtype_val.subtype_mk _
lemma toClosed_ne0(t:J):toClosed t≠0:=fun h=>t.2.1.ne' (congrArg Subtype.val h)
lemma toClosed_ne1(t:J):toClosed t≠1:=fun h=>t.2.2.ne (congrArg Subtype.val h)

variable {Y:Set ℂ}(γ:C(I,ℂ))
    (hγ:∀t:I,t≠0→t≠1→ γ t∈Y)

def gapPath : J→Y:=fun t=>⟨γ (toClosed t),hγ _ (toClosed_ne0 t) (toClosed_ne1 t)⟩
lemma gapPath_cont:Continuous (gapPath γ hγ):=(γ.continuous.comp toClosed_cont).subtype_mk _

/-- Exact properness of true open-interval restriction of a completed
physical gap, since its only two endpoints are outside the physical
punctured surface. -/
theorem actual_complete_gap_proper (h0:γ 0∉Y)(h1:γ 1∉Y):IsProperMap (gapPath γ hγ):=by
  refine isProperMap_iff_isCompact_preimage.2 ⟨gapPath_cont γ hγ,fun C hC=>?_⟩
  let B:Set ℂ:=Subtype.val '' C
  have hBc:IsCompact B:=hC.image continuous_subtype_val
  have hBsub:B⊆Y:=by rintro z ⟨w,hw,rfl⟩;exact w.2
  let A:=γ ⁻¹' B
  have hAc:IsCompact A:=(hBc.isClosed.preimage γ.continuous).isCompact
  have hA0:0∉A:=fun hh=>h0 (hBsub hh)
  have hA1:1∉A:=fun hh=>h1 (hBsub hh)
  have hAr:Subtype.val '' A⊆J:=by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨lt_of_le_of_ne u.2.1 (fun he=>hA0 ((Subtype.ext he.symm :u=0) ▸ hu)),
      lt_of_le_of_ne u.2.2 (fun he=>hA1 ((Subtype.ext he:u=1) ▸ hu))⟩
  have hIm:Subtype.val '' (gapPath γ hγ ⁻¹' C)=Subtype.val '' A:=by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨toClosed t,⟨gapPath γ hγ t,ht,rfl⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      let t:J:=⟨u,hAr ⟨u,hu,rfl⟩⟩
      have he:toClosed t=u:=Subtype.ext rfl
      obtain ⟨w,hw,hwe⟩:=hu
      have hwEq:gapPath γ hγ t=w:=Subtype.ext (by change γ (toClosed t)=(w:ℂ);rw [he];exact hwe.symm)
      exact ⟨t,by change gapPath γ hγ t∈C; rwa [hwEq],rfl⟩
  rw [Subtype.isCompact_iff,hIm]
  exact hAc.image continuous_subtype_val

variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}

/-- The marked end contains its physical missing boundary: inner via
the actual compact hole, outer via the complement of the outer disk. -/
def endBoundary (U:Set ℂ)(K:Fin p→Set ℂ)(e:Option (Fin p)):Set ℂ:=e.elim Uᶜ K

theorem endBoundary_outside (e:Option (Fin p)):
    endBoundary U K e⊆(physicalDomain U K)ᶜ:=by
  cases e with
  | none=>exact fun z hz hY=>hz hY.1
  | some j=>exact fun z hz hY=>hY.2 (mem_iUnion.2 ⟨j,hz⟩)

/-- A true physical boundary point has an actual open neighborhood
whose punctured portion lies inside any prescribed low collar. This
is the exact geometric endpoint assertion used for complete gaps. -/
theorem actual_end_neighborhood (E:EndExhaustion (U:=U) (K:=K) P h)
    (e:Option (Fin p)){x:ℂ}(hx:x∈endBoundary U K e){ε:ℝ}(hε:0<ε):
    ∃O:Set ℂ,IsOpen O∧x∈O∧O∩physicalDomain U K⊆P e '' S ε:=by
  cases e with
  | none=>
    obtain ⟨C,hCU,hCc,hLow⟩:=E.outer ε hε
    exact ⟨Cᶜ,hCc.isClosed.isOpen_compl,fun ht=>hx (hCU ht),fun z hz=>hLow ⟨hz.2,hz.1⟩⟩
  | some j=>
    obtain ⟨O,hOo,hK,hLow⟩:=E.inner j ε hε
    exact ⟨O,hOo,hK hx,hLow⟩

/-- Genuine physical complete gap produces both true low-tail
markings. There is no prerequisite landing map or boundary LC. -/
theorem actual_gap_low_tails (E:EndExhaustion (U:=U) (K:=K) P h)
    (γ:C(I,ℂ))(hγ:∀t:I,t≠0→t≠1→ γ t∈physicalDomain U K)
    (e f:Option (Fin p))(he:γ 0∈endBoundary U K e)(hf:γ 1∈endBoundary U K f):
    (∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(gapPath γ hγ t:ℂ)∈P e '' S ε)∧
    (∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(gapPath γ hγ t:ℂ)∈P f '' S ε):=by
  constructor
  · intro ε hε
    obtain ⟨O,hOo,h0,hLow⟩:=actual_end_neighborhood E e he hε
    have hN:γ ⁻¹' O∈𝓝 (0:I):=γ.continuous.continuousAt.preimage_mem_nhds (hOo.mem_nhds h0)
    obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 hN
    refine ⟨r,hr,fun t ht=>hLow ⟨hR ?_,(gapPath γ hγ t).2⟩⟩
    change dist (t:ℝ) 0<r
    simpa [Real.dist_eq,abs_of_pos t.2.1] using ht
  · intro ε hε
    obtain ⟨O,hOo,h1,hLow⟩:=actual_end_neighborhood E f hf hε
    have hN:γ ⁻¹' O∈𝓝 (1:I):=γ.continuous.continuousAt.preimage_mem_nhds (hOo.mem_nhds h1)
    obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 hN
    refine ⟨r,hr,fun t ht=>hLow ⟨hR ?_,(gapPath γ hγ t).2⟩⟩
    change dist (t:ℝ) 1<r
    rw [Real.dist_eq,abs_of_neg (sub_neg.2 t.2.2)]
    linarith

/-- Actual completed finite gap, with physically determined distinct
end labels unless trivial; in the nontrivial case a genuine canonical
Arc and its marked physical representative follow automatically. -/
theorem actual_complete_gap_class (L:PhysicalHoles U K)
    (H:Sys (physicalDomain U K) (physicalF U K) P h)
    (E:EndExhaustion (U:=U) (K:=K) P h)(D:LowSystem H)
    (γ:C(I,ℂ))(hγ:∀t:I,t≠0→t≠1→ γ t∈physicalDomain U K)
    (e f:Option (Fin p))(he:γ 0∈endBoundary U K e)(hf:γ 1∈endBoundary U K f):
    IsProperMap (gapPath γ hγ)∧
    (PTriv (gapPath γ hγ)∨∃a:Arc P h,∃A:MarkedPath (Y:=physicalDomain U K) a,
      a.e=e∧a.f=f∧A.path=gapPath γ hγ):=by
  refine ⟨actual_complete_gap_proper γ hγ (endBoundary_outside e he) (endBoundary_outside f hf),?_⟩
  by_cases hT:PTriv (gapPath γ hγ)
  · exact Or.inl hT
  · right
    obtain ⟨hStart,hFinish⟩:=actual_gap_low_tails E γ hγ e f he hf
    apply actual_nontrivial_proper_path_marking H D L.openDomain e f (gapPath γ hγ) (gapPath_cont γ hγ) hStart hFinish ?_ hT
    intro C hC i
    let C₀: Set ℂ:=Subtype.val '' C
    have hCc:IsCompact C₀:=hC.image continuous_subtype_val
    have hCY:C₀⊆physicalDomain U K:=by rintro _ ⟨z,hz,rfl⟩;exact z.2
    cases i with
    | none=>exact ⟨C₀,fun z hz=>(hCY hz).1,hCc,subset_rfl⟩
    | some j=>
      apply hCc.isClosed.isOpen_compl.mem_nhdsSet.2
      intro z hz hzC
      exact (hCY hzC).2 (mem_iUnion.2 ⟨j,hz⟩)

end GeneralMultibrot.ActualPrimitivePhysicalGapPaths

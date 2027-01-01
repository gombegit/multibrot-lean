/-
Real-parameter registry of the literal consecutive compact
contacts of the SAME chosen complete original labeled paths.
Only noncorner labels require a meaningful star tag, but
every gap (including arbitrarily many trivial or peripheral
lower-lower gaps) is retained in the real gap set.
Source-only.
-/
module
public import GeneralMultibrot.ActualALFixedRegistryLiteralMetricRoute
public import GeneralMultibrot.CanonicalFiniteEssentialGaps
public import GeneralMultibrot.ActualALLiteralNonvisitExistence
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ActualALLiteralDepthMetricTests GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualALPhysicalCornerMass
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 2800000
local notation "Ipar" => Ioo (0:ℝ) 1

def realGap (st:I×I):ℝ×ℝ:=((st.1:ℝ),(st.2:ℝ))
theorem realGap_injective:Injective realGap:=by
  intro s t h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem actual_real_contact_intervals_disjoint {C:Set I}{st uv:I×I}
    (hs:st∈actualContactGaps C)(hu:uv∈actualContactGaps C)(hne:st≠uv):
    Disjoint (Ioo (realGap st).1 (realGap st).2) (Ioo (realGap uv).1 (realGap uv).2):=by
  rcases lt_trichotomy st.1 uv.1 with h|h|h
  · have he:st.2≤uv.1:=actual_gaps_ordered hs hu h
    exact disjoint_left.2 (fun z hz hw=>not_lt_of_ge (show (st.2:ℝ)≤(uv.1:ℝ) from he) (hw.1.trans hz.2))
  · exact False.elim (hne (actual_gaps_same_start hs hu h))
  · have he:uv.2≤st.1:=actual_gaps_ordered hu hs h
    exact disjoint_left.2 (fun z hz hw=>not_lt_of_ge (show (uv.2:ℝ)≤(st.1:ℝ) from he) (hz.1.trans hw.2))

/-- ALL true contact gaps, not an independently selected finite
subset. Their real endpoints and intervals are the actual
affine original path coordinates. -/
def actual_literal_contact_registry {m:ℕ}{W:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{ι:ℂ→ℂ}{U:Set ℂ}
    (L:∀k,MarkedInitialLift (W k) (q k) ι U)
    {Star:Type}(G:Set (Fin m×ℝ))(γ:Fin m×ℝ→C(I,ℂ))(K:Set ℂ)
    (hGood:∀ell∈G,∀t∈Ipar,linePt ell.2 t∈(L ell.1).Good)
    (tag:Fin m×ℝ→(ℝ×ℝ)→Option Star):LiteralGaps (Star:=Star) L G where
  complete:=hGood
  gaps:=fun ell=>realGap ''actualContactGaps ((γ ell)⁻¹'K)
  bounds:=fun ell he g hg=>by
    obtain ⟨st,hst,rfl⟩:=hg
    exact ⟨st.1.2.1,hst.2.2.1,st.2.2.2⟩
  disjoint:=fun ell he g hg h hh hne=>by
    obtain ⟨st,hst,rfl⟩:=hg
    obtain ⟨uv,huv,rfl⟩:=hh
    exact actual_real_contact_intervals_disjoint hst huv (fun e=>hne (congrArg realGap e))
  tag:=tag

/-- Only the genuinely cross-island gaps need the finite visit
set: infinitely many same-island essential peripheral gaps
are still valid lower-lower paths and are not counted as
changing physical island labels. -/
theorem actual_finite_cross_island_gaps {n:ℕ}{Star:Type}
    (K:Fin n→Set ℂ)(hK:∀i,IsCompact (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (γ:C(I,ℂ))(ν:I×I→Option Star)
    (hTag:∀st∈actualContactGaps (γ⁻¹'(⋃i,K i)),ν st≠none→
      ∃i j:Fin n,i≠j∧γ st.1∈K i∧γ st.2∈K j):
    {st:I×I|st∈actualContactGaps (γ⁻¹'(⋃i,K i))∧ν st≠none}.Finite:=by
  classical
  let O(i:Fin n):Set ℂ:=(⋃j∈(Finset.univ.erase i),K j)ᶜ
  have hO:∀i,IsOpen (O i):=fun i=>((Finset.univ.erase i).finite_toSet.isCompact_biUnion (fun j _=>hK j)).isClosed.isOpen_compl
  have hKO:∀i,K i⊆O i:=by
    intro i z hz hb
    obtain ⟨j,hj,hzj⟩:=mem_iUnion₂.1 hb
    exact disjoint_left.1 (hDis (Ne.symm (Finset.mem_erase.1 hj).1)) hz hzj
  have hOD:∀i j,i≠j→Disjoint (O i) (K j):=by
    intro i j hne
    exact disjoint_left.2 (fun z hz hk=>hz (mem_iUnion₂.2 ⟨j,Finset.mem_erase.2 ⟨hne.symm,Finset.mem_univ _⟩,hk⟩))
  obtain ⟨δ,hδ,hShort⟩:=actual_short_gap_same_island K O hK hO hKO hOD γ
  refine actual_finite_nontrivial_contact_gaps (C:=γ⁻¹'(⋃i,K i)) (fun _ hst=>hst.1) hδ ?_
  intro st hst hLen hTag'
  obtain ⟨i,hi,h'i,_⟩:=hShort st hst hLen
  obtain ⟨a,b,hne,ha,hb⟩:=hTag st hst hTag'.2
  have he:i=a:=by
    by_contra h
    exact disjoint_left.1 (hDis h) hi ha
  have hf:i=b:=by
    by_contra h
    exact disjoint_left.1 (hDis h) h'i hb
  exact hne (he.symm.trans hf)

end GeneralMultibrot.ActualALMeasuredSelection

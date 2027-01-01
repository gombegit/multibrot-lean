/- Actual contact intervals in the real height parameter of the
literal normalized lifted leaf. This bridges the real physical
contact gap definition to the measured masks, retaining exactly
each interval (including gaps at an ideal/compact endpoint).
No finiteness of all contact gaps is assumed. Source-only. -/
module
public import GeneralMultibrot.ActualALLiteralDepthMetricTests
public import GeneralMultibrot.CanonicalFiniteEssentialGaps
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open scoped Classical
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.CanonicalActualCompleteLiftSegment (actualLiftedLeaf)
namespace GeneralMultibrot.ActualALLiteralContactRegistry
set_option autoImplicit false
set_option maxHeartbeats 1400000

def realGap (st:I×I):ℝ×ℝ:=((st.1:ℝ),(st.2:ℝ))

theorem realGap_injective:Injective realGap:=by
  intro a b he
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

theorem actual_contact_real_gap_disjoint {C:Set I}{st ab:I×I}
    (hs:st∈actualContactGaps C)(ha:ab∈actualContactGaps C)(hne:st≠ab):
    Disjoint (Ioo (st.1:ℝ) (st.2:ℝ)) (Ioo (ab.1:ℝ) (ab.2:ℝ)):=by
  rcases lt_trichotomy st.1 ab.1 with hl|he|hr
  · have h:=actual_gaps_ordered hs ha hl
    exact disjoint_left.2 fun x hx hy=>not_lt_of_ge (hx.2.le.trans h) hy.1
  · exact False.elim (hne (actual_gaps_same_start hs ha he))
  · have h:=actual_gaps_ordered ha hs hr
    exact disjoint_left.2 fun x hx hy=>not_lt_of_ge (hy.2.le.trans h) hx.1

variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{ι:ℂ→ℂ}{D:Set ℂ}
variable (L:∀i,MarkedInitialLift (X i) (q i) ι D)
variable {Star:Type}(G:Set (Fin m×ℝ))
variable (γ:Fin m×ℝ→C(I,ℂ))(K:Set ℂ)
variable (tag:Fin m×ℝ→(I×I)→Option Star)

/-- Exact registry on the chosen physical lifted leaf. The
caller supplies the real class tag on each actual gap from the
global H1/S1/S2 classification, not a second contact set. -/
def actual_contact_registry
    (hComplete:∀ell∈G,∀t∈Ioo (0:ℝ) 1,linePt ell.2 t∈(L ell.1).Good):
    LiteralGaps (Star:=Star) L G where
  complete:=hComplete
  gaps:=fun ell=>realGap '' actualContactGaps (γ ell ⁻¹' K)
  bounds:=by
    rintro ell _ g ⟨st,hst,rfl⟩
    exact ⟨st.1.2.1,hst.2.2.1,st.2.2.2⟩
  disjoint:=by
    rintro ell _ g ⟨st,hs,rfl⟩ k ⟨ab,ha,rfl⟩ hne
    exact actual_contact_real_gap_disjoint hs ha (fun he=>hne (congrArg realGap he))
  tag:=fun ell g=>tag ell (Function.invFun realGap g)

theorem actual_registry_gap_tag (hComplete:∀ell∈G,∀t∈Ioo (0:ℝ) 1,linePt ell.2 t∈(L ell.1).Good)
    (ell:Fin m×ℝ)(st:I×I):
    (actual_contact_registry L G γ K tag hComplete).tag ell (realGap st)=tag ell st:=by
  change tag ell (Function.invFun realGap (realGap st))=tag ell st
  rw[Function.leftInverse_invFun realGap_injective st]

theorem actual_registry_literal_affine (hLiteral:∀ell∈G,∀v∈Ioo (0:I) 1,
    γ ell v=actualLiftedLeaf L ell (v:ℝ))
    {ell:Fin m×ℝ}(he:ell∈G)(st:I×I)(hst:st∈actualContactGaps (γ ell ⁻¹'K))
    {r:I}(hr:r∈Ioo (0:I) 1):
    γ ell (Icc.convexComb st.1 st.2 r)=
      actualLiftedLeaf L ell ((st.1:ℝ)+(r:ℝ)*((st.2:ℝ)-(st.1:ℝ))):=by
  have hs:(st.1:ℝ)<(st.2:ℝ):=hst.2.2.1
  have h0:0<(r:ℝ):=hr.1
  have h1:(r:ℝ)<1:=hr.2
  have hMid:((Icc.convexComb st.1 st.2 r):ℝ)=(st.1:ℝ)+(r:ℝ)*((st.2:ℝ)-(st.1:ℝ)):=by
    rw[Icc.coe_convexComb];ring
  have hInside:Icc.convexComb st.1 st.2 r∈Ioo (0:I) 1:=by
    change 0<((Icc.convexComb st.1 st.2 r):ℝ) ∧ ((Icc.convexComb st.1 st.2 r):ℝ)<1
    rw[hMid]
    have hPos:=mul_pos h0 (sub_pos.mpr hs)
    have hLess:=mul_lt_mul_of_pos_right h1 (sub_pos.mpr hs)
    constructor <;> linarith only [hPos,hLess,st.1.2.1,st.2.2.2]
  rw[hLiteral ell he _ hInside,hMid]

end GeneralMultibrot.ActualALLiteralContactRegistry

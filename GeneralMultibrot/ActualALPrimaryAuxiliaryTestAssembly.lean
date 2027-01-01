/- S4/S8 common primary/auxiliary actual metric atlas. One
primary sheet per actual original class is chosen by its true
inverse-star component containing the designated physical
center. The auxiliary set contains only sheets incident to
the finite main-star palette, excluding primary sheets.
Every unit-gain input is an actual literal affine gap on the
same measured lift, not a scalar width assertion.
Pending actual H1/S2 instantiation and fresh kernel checks. -/
module
public import GeneralMultibrot.ActualALIncidentAuxiliaryMetric
public import GeneralMultibrot.ActualALLiteralSheetEndPin
public import GeneralMultibrot.ActualALFirstOtherStarGap
public import GeneralMultibrot.ActualALPrescribedMetricStarRegistry
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal BigOperators
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ActualALSheetMetricAggregate GeneralMultibrot.ActualALIncidentAuxiliaryMetric
open GeneralMultibrot.ActualALMeasuredStarSelection GeneralMultibrot.ActualALFullMeasuredLiftFlow
open GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.ParametricWidth
namespace GeneralMultibrot.ActualALPrimaryAuxiliaryTestAssembly
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {p m e:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys Y N P h}(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)
variable (Wset:Finset (Fin m))(B:SheetAtlas (X:=D.X) (J:=Wset×Fin e))
variable (hLabels:∀j,B.label j=j.1.val)
variable {X:Set ℂ}{F:ℂ→ℂ}(StarDomain:Wset→Set ℂ)(C:Wset→Fin e→Set ℂ)(center:ℂ)
variable (hParts:∀i:Wset,∀w∈X∩F⁻¹'(StarDomain i),∃!j:Fin e,w∈C i j)
variable (J:Finset Wset)(hCenter:∀i∈J,center∈X∩F⁻¹'(StarDomain i))

include hLabels hParts hCenter in
/-- Each primary sheet is chosen by the actual inverse physical
star component containing the center. For every chosen label
there is exactly one such component in the true covering. -/
theorem actual_primary_sheet_indices:
    ∃Pr:Finset (Wset×Fin e),
      (∀j,j∈Pr↔j.1∈J∧center∈C j.1 j.2)∧
      (∀i∈J,∃!l:Fin e,(i,l)∈Pr)∧
      (∀k:Fin m,(Pr.filter fun j=>B.label j=k).card≤1):=by
  classical
  let Pr:Finset (Wset×Fin e):=Finset.univ.filter fun j=>j.1∈J∧center∈C j.1 j.2
  have hPr:∀j,j∈Pr↔j.1∈J∧center∈C j.1 j.2:=by intro j;simp[Pr]
  have hUni(i:Wset)(hi:i∈J):∃!l:Fin e,(i,l)∈Pr:=by
    obtain ⟨l,hl,hU⟩:=hParts i center (hCenter i hi)
    exact ⟨l,(hPr _).2 ⟨hi,hl⟩,fun k hk=>hU k ((hPr _).1 hk).2⟩
  refine ⟨Pr,hPr,hUni,?_⟩
  intro k
  have hPair:∀j∈Pr.filter (fun j=>B.label j=k),∀l∈Pr.filter (fun j=>B.label j=k),j=l:=by
    intro j hj l hl
    have hJ: j.1.val=k:= (hLabels j).symm.trans (Finset.mem_filter.1 hj).2
    have hL: l.1.val=k:= (hLabels l).symm.trans (Finset.mem_filter.1 hl).2
    have he:j.1=l.1:=Subtype.ext (hJ.trans hL.symm)
    obtain ⟨u,v⟩:=j
    obtain ⟨u',v'⟩:=l
    dsimp at he
    subst u'
    obtain ⟨v₀,hv₀,hUni⟩:= hUni u ((hPr _).1 (Finset.mem_filter.1 hj).1).1
    exact Prod.ext rfl ((hUni v (Finset.mem_filter.1 hj).1).trans (hUni v' (Finset.mem_filter.1 hl).1).symm)
  exact Finset.card_le_one.mpr hPair

include hLabels in
/-- The primary metric costs at most the sum of its actual
original canonical class widths, with precisely one selected
sheet per such class. -/
theorem actual_primary_area (Pr:Finset (Wset×Fin e))
    (hPr:∀j∈Pr,j.1∈J)(hOne:∀k:Fin m,(Pr.filter fun j=>B.label j=k).card≤1):
    ∫⁻z,(metric B Pr z)^2≤ENNReal.ofReal (starWeight D (J.image (fun j:Wset=>j.val))):=by
  have hLabel:∀j∈Pr,B.label j∈J.image (fun j:Wset=>j.val):=by
    intro j hj
    rw[hLabels]
    exact Finset.mem_image.2 ⟨j.1,hPr j hj,rfl⟩
  have h:=actual_metric_local_area B (fun k=>D.rect.nonneg k) Pr (J.image (fun j:Wset=>j.val)) 1
    hLabel (fun k _=>hOne k)
  simpa [starWeight] using h

variable {n:ℕ}(lo hi:Wset×Fin e→Fin n)(phase:Fin n→Fin p)
variable {dmax:ℕ}(Ends:ActualEndpointCensus a D B lo hi phase dmax)

variable {U:Set ℂ}{ι:ℂ→ℂ}
variable (L:∀k,MarkedInitialLift (D.X k) (D.q k) ι U)
variable {Star:Type}(G:Set (Fin m×ℝ))(A:LiteralGaps (Star:=Star) L G)(x:Star)
variable (Flow₀:ActualOriginalFlow L)
variable (Pr:Finset (Wset×Fin e))(Incident:Finset (Fin n))
local notation "W"=>starWeight D (J.image (fun j:Wset=>j.val))
local notation "Aux"=>auxiliary lo hi Incident Pr

/-- Monotone length of the exact same physical affine path
under the accumulated metric of its genuinely selected sheet. -/
theorem actual_literal_selected_sheet_unit
    {ell:Fin m×ℝ}{st:ℝ×ℝ}(V:Finset (Wset×Fin e)){j:Wset×Fin e}(hj:j∈V)
    (hUnit:gapUnit L (B.ρ j) ell st):
    gapUnit L (metric B V) ell st:=by
  obtain ⟨gd,hg⟩:=hUnit
  refine ⟨gd,hg.trans ?_⟩
  unfold length
  exact lintegral_mono fun t=>actual_metric_dominates B V j hj _

private theorem auxiliary_mem_of_low {J:Type} [Fintype J] (lo hi:J→Fin n)
    (I:Finset (Fin n)) (P:Finset J) {j:J} (h:j∉P) (hi':lo j∈I):
    j∈auxiliary lo hi I P:=
  Finset.mem_filter.2 ⟨Finset.mem_univ _,Or.inl hi',h⟩

include hLabels Ends Flow₀ in
/-- Assemble the actual same-depth tests. hMainRoute is the
literal proper gap with the exact primary sheet selected by the
actual star center; hOtherRoute is the first actual other-star
gap with actual starting compact label in Incident and with
non-primary actual sheet. These topological route inputs are
precisely the remaining actual H1/S2 composition, not an assumed
analytic mass or scalar gain. -/
theorem actual_depth_test_of_selected_sheet_routes
    {d b S₀:ℕ}(hd:2≤d)(hCard:Incident.card≤b)(hDegree:dmax≤d^S₀)
    {K:ℝ}(hK:0<K)(hW:K/(16*(d:ℝ))≤W)
    (hScale:∀i∈Incident,1/h (some (phase i))≤2*K)
    (hInc:∀e,∑k,incid a k e*D.X k≤1/h e)
    (hPr:∀j∈Pr,j.1∈J)(hOne:∀k:Fin m,(Pr.filter fun j=>B.label j=k).card≤1)
    (Corner:Set (Fin m×ℝ))
    (hMain:∀ell∈G\Corner,∃g∈A.gaps ell,A.tag ell g=some x)
    (hMainRoute:∀ell∈G\Corner,∀g∈A.gaps ell,A.tag ell g=some x→
      ∃j∈Pr,gapUnit L (B.ρ j) ell g)
    (hOtherRoute:∀ell∈excursion L G A x\Corner,
      ∃g∈A.gaps ell,A.tag ell g≠none∧A.tag ell g≠some x∧
        ∃j:Wset×Fin e,lo j∈Incident∧j∉Pr∧gapUnit L (B.ρ j) ell g):
    ∃Test:DepthTest L G A x W (32*(d:ℝ)*(b:ℝ)*(d:ℝ)^S₀),Test.corner=Corner:=by
  have hArea₀:=actual_primary_area a D Wset B hLabels J Pr hPr hOne
  have hArea₁:=actual_auxiliary_uniform_area a D B lo hi phase Ends Incident Pr hd hCard hDegree hK hW hScale hInc
  have hArea₀':∫⁻z,(metric B Pr z)^2 ∂volume.restrict U≤ENNReal.ofReal W:=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans hArea₀
  have hArea₁':∫⁻z,(metric B Aux z)^2 ∂volume.restrict U≤ENNReal.ofReal ((32*(d:ℝ)*(b:ℝ)*(d:ℝ)^S₀)*W):=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans hArea₁
  refine ⟨⟨Flow₀,Corner,metric B Pr,metric B Aux,actual_metric_meas B Pr,actual_metric_meas B Aux,
    hArea₀',hArea₁',actual_auxiliary_metric_disjoint a D B lo hi Incident Pr,hMain,?_,?_⟩,rfl⟩
  · intro ell he g hg hTag
    obtain ⟨j,hj,hU⟩:=hMainRoute ell he g hg hTag
    exact actual_literal_selected_sheet_unit a D Wset B L Pr hj hU
  · intro ell he
    obtain ⟨g,hg,hTag,hOther,j,hj,hN,hU⟩:=hOtherRoute ell he
    have hAux:j∈Aux:=auxiliary_mem_of_low lo hi Incident Pr hN hj
    exact ⟨g,hg,hTag,hOther,actual_literal_selected_sheet_unit a D Wset B L Aux hAux hU⟩

end GeneralMultibrot.ActualALPrimaryAuxiliaryTestAssembly

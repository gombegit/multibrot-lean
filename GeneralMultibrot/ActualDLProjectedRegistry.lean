/-
The actual finite prior-prefix registry may have been constructed
in a filled source chart. Send each selected literal smooth
subcurve through the same actual holomorphic immersion to the
original physical plane. W3 preserves the width budget and
exact arclength scaling preserves the Subcurve relation.
-/
module
public import GeneralMultibrot.ActualDLProjectSubcurve
public import GeneralMultibrot.ActualDLCoreLiftWidth
public import GeneralMultibrot.ActualDLFatThinRegistry

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.ActualDLCoreLiftWidth (actual_smooth_lift_width_lower)
open GeneralMultibrot.ActualDLPhysicalSide
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Genuine smooth physical family with all curves in actual U. -/
def SmoothFamilyIn (U:Set ℂ)(Γ:Set (Curve Ipar ℂ)):Prop:=
  ∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),
    MapsTo g Ipar U∧γ=smoothCurve g gd.continuousOn

/-- Every actual registry member is a true smooth curve in its
physical source domain. -/
theorem StandardObstacleData.family_smooth_in {d:ℕ}{hd:2≤d}{c:ℂ}{U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
    (Z:StandardObstacleData hd c U M Dmax m)(i:Z.RegistryIndex):
    SmoothFamilyIn U (Z.family i):=by
  intro γ hγ
  change Nonempty (ArcLift (shiftProj_diff (Z.B.chart.af.diff.comp Z.R.Rd Z.R.Rm) (i.2.val:ℤ)) (Z.u i.1) (Z.v i.1) m γ) at hγ
  obtain ⟨L⟩:=hγ
  let P:=shiftProj (Z.B.P∘Z.R.R) (i.2.val:ℤ)
  let g:ℝ→ℂ:=fun t=>P (ArcLift.g L t)
  have Pd:=shiftProj_diff (Z.B.chart.af.diff.comp Z.R.Rd Z.R.Rm) (i.2.val:ℤ)
  have gd:DifferentiableOn ℝ g Ipar:=(Pd.restrictScalars ℝ).comp L.gd L.gm
  have gm:MapsTo g Ipar U:=by
    intro t ht
    have hz:=CanonicalIdeal.add_mem (L.gm ht) (i.2.val:ℤ)
    exact (Z.B.chart.af.maps (Z.R.Rm hz)).1
  exact ⟨g,gd,gm,L.eq_curve⟩

theorem bothIslandPrefixes_smooth_in {κ:Type*}(U:Set ℂ)(K:κ→Set ℂ)(i j:κ):
    SmoothFamilyIn U (bothIslandPrefixes U K i j):=by
  intro γ hγ
  obtain ⟨P,_,_⟩:=hγ
  exact ⟨P.g,P.diff,P.maps,P.curve⟩

/-- All actual smooth projected images of a family. -/
def smoothProjectedFamily {U:Set ℂ}{Q:ℂ→ℂ}(Qd:DifferentiableOn ℂ Q U)
    (Γ:Set (Curve Ipar ℂ)):Set (Curve Ipar ℂ):=
  {γ|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
    smoothCurve g gd.continuousOn∈Γ∧
    γ=smoothCurve (Q∘g) (Qd.continuousOn.comp gd.continuousOn gm)}

theorem actual_smooth_projected_family_width {U:Set ℂ}(hU:IsOpen U)
    {Q:ℂ→ℂ}(Qd:DifferentiableOn ℂ Q U)(Qn:∀z∈U,deriv Q z≠0)
    (Γ:Set (Curve Ipar ℂ)):
    width volume (smoothProjectedFamily Qd Γ)≤width volume Γ:=
  actual_smooth_lift_width_lower hU Qd Qn _ Γ (fun γ hγ=>hγ)

/-- A true earlier prefix registry and actual chosen lift of an
original physical prefix supply a literal projected subcurve.
The same immersion and same actual prefix are used throughout. -/
theorem actual_projected_registry_subcurve {U:Set ℂ}(hU:IsOpen U)
    {Q:ℂ→ℂ}(Qd:DifferentiableOn ℂ Q U)
    {Γ Δ:Set (Curve Ipar ℂ)}(hΔ:SmoothFamilyIn U Δ)
    (hPrior:∀γ∈Γ,∃δ∈Δ,Subcurve γ δ):
    ∀γ∈smoothProjectedFamily Qd Γ,∃δ∈smoothProjectedFamily Qd Δ,Subcurve γ δ:=by
  intro γ hγ
  obtain ⟨g,gd,gm,hg,rfl⟩:=hγ
  obtain ⟨δ,hδ,hSub⟩:=hPrior _ hg
  obtain ⟨b,bd,bm,rfl⟩:=hΔ δ hδ
  exact ⟨_,⟨b,bd,bm,hδ,rfl⟩,actual_smooth_holomorphic_project_subcurve hU Qd gd bd gm bm hSub⟩

/-- Actual finite side registry and genuine final crossing registry
transport through the same physical immersion with no extra width
factor and the exact physical source-prefix subcurve relation. -/
theorem actual_projected_finite_registry {U:Set ℂ}(hU:IsOpen U)
    {Q:ℂ→ℂ}(Qd:DifferentiableOn ℂ Q U)(Qn:∀z∈U,deriv Q z≠0)
    {Γ C:Set (Curve Ipar ℂ)}{N:ℕ}(A:Fin N→Set (Curve Ipar ℂ))
    (hCS:SmoothFamilyIn U C)(hAS:∀i,SmoothFamilyIn U (A i))
    {M V:ℝ}{Dmax m:ℕ}
    (hA:∀i,width volume (A i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))
    (hC:width volume C≤ENNReal.ofReal (V*(M+1)))
    (hPrior:∀γ∈Γ,∃δ∈C∪⋃i,A i,Subcurve γ δ):
    ∃(A':Fin N→Set (Curve Ipar ℂ))(C':Set (Curve Ipar ℂ)),
      (∀i,width volume (A' i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C'≤ENNReal.ofReal (V*(M+1))∧
      ∀γ∈smoothProjectedFamily Qd Γ,∃δ∈C'∪⋃i,A' i,Subcurve γ δ:=by
  let A':Fin N→Set (Curve Ipar ℂ):=fun i=>smoothProjectedFamily Qd (A i)
  let C':Set (Curve Ipar ℂ):=smoothProjectedFamily Qd C
  refine ⟨A',C',fun i=>(actual_smooth_projected_family_width hU Qd Qn (A i)).trans (hA i),
    (actual_smooth_projected_family_width hU Qd Qn C).trans hC,?_⟩
  have hS:SmoothFamilyIn U (C∪⋃i,A i):=by
    intro γ hγ
    rcases hγ with h|h
    · exact hCS γ h
    · obtain ⟨i,hi⟩:=mem_iUnion.1 h
      exact hAS i γ hi
  intro γ hγ
  obtain ⟨δ,hδ,hSub⟩:=actual_projected_registry_subcurve hU Qd hS hPrior γ hγ
  obtain ⟨g,gd,gm,hg,rfl⟩:=hδ
  rcases hg with hc|ha
  · exact ⟨_,Or.inl ⟨g,gd,gm,hc,rfl⟩,hSub⟩
  · obtain ⟨i,hi⟩:=mem_iUnion.1 ha
    exact ⟨_,Or.inr (mem_iUnion.2 ⟨i,g,gd,gm,hi,rfl⟩),hSub⟩

end GeneralMultibrot.ActualDLRealAttachment

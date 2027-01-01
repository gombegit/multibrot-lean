/-
Orientation-inclusive true AL corner exclusion. A reversed
canonical representative is exactly the same original affine gap
traversed backwards, never a new original measured leaf. The
physical corner families are unchanged; their W3+W4 cost is paid
once for the union over both orientations. Source-only recovery.
-/
module
public import GeneralMultibrot.ActualALPhysicalCornerMass
public import GeneralMultibrot.ActualALCanonicalPairOrientation
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal Real BigOperators
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualMeasuredBadLeafWidth GeneralMultibrot.CanonicalActualLightGapProjection
open GeneralMultibrot.CanonicalActualCompleteLiftSegment
open GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.ActualALFullRectangleCornerLoss GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualALPhysicalCornerMass
set_option autoImplicit false
set_option maxHeartbeats 3000000
local notation "Ipar"=>Ioo (0:ℝ) 1

def orientedGapOffset (g:ℝ×ℝ)(rev:Bool):ℝ:=if rev then g.2 else g.1
def orientedGapSlope (g:ℝ×ℝ)(rev:Bool):ℝ:=if rev then g.1-g.2 else g.2-g.1
def orientedGapTime (g:ℝ×ℝ)(rev:Bool)(t:ℝ):ℝ:=orientedGapOffset g rev+t*orientedGapSlope g rev

theorem actual_oriented_gap_time (g:ℝ×ℝ)(rev:Bool)(t:ℝ):
    orientedGapTime g rev t=g.1+actualALOrientReal rev t*(g.2-g.1):=by
  cases rev <;> simp [orientedGapTime,orientedGapOffset,orientedGapSlope,actualALOrientReal] <;> ring

theorem actual_oriented_gap_slope_ne {g:ℝ×ℝ}(h:g.1<g.2)(rev:Bool):
    orientedGapSlope g rev≠0:=by
  cases rev
  · exact (sub_pos.mpr h).ne'
  · exact (sub_neg.mpr h).ne

theorem actual_oriented_gap_time_maps {g:ℝ×ℝ}(hs:0≤g.1)(hm:g.1<g.2)(ht:g.2≤1)(rev:Bool):
    MapsTo (orientedGapTime g rev) Ipar Ipar:=by
  intro t h
  have hRev:actualALOrientReal rev t∈Ipar:=by
    cases rev
    · exact h
    · exact ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩
  rw [actual_oriented_gap_time]
  exact ⟨by nlinarith [mul_pos hRev.1 (sub_pos.mpr hm)],
    by nlinarith [mul_pos (sub_pos.mpr hRev.2) (sub_pos.mpr hm)]⟩

variable {p m:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys Y N P h}(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)
variable (M:∀i,FullMarkedFlower H (a i))(Wset:Finset (Fin m))
variable {U X:Set ℂ}{ι F:ℂ→ℂ}
variable (L:∀k,MarkedInitialLift (D.X k) (D.q k) ι U)
variable {Star:Type}(G:Set (Fin m×ℝ))(A:LiteralGaps (Star:=Star) L G)

section
variable {a}

def orientedLiteralGap (ell:Fin m×ℝ)(g:ℝ×ℝ)(rev:Bool)(t:ℝ):ℂ:=
  actualLiftedLeaf L ell (orientedGapTime g rev t)

end

def cornerBadOriented:Set (Fin m×ℝ):={ell|ell∈G∧∃g∈A.gaps ell,∃rev:Bool,
  ∃i:Wset,∃right:Bool,∃(u:ℝ→ℂ),
    DifferentiableOn ℝ u Ipar∧
    MapsTo u Ipar (Bx (M i.val).M.R.W)∧
    MapsTo (orientedLiteralGap D L ell g rev) Ipar X∧
    (∀r∈Ipar,F (orientedLiteralGap D L ell g rev r)=fullCoord a M Wset i (u r))∧
    ∃x y:ℝ,Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))∧
      Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+I))∧corner (M i.val).M.R.W right x y}

/-- Both directions use the SAME finite family of physical
corner tests. In particular the cost has no additional degree
or multiplicative factor depending on the absolute period. -/
theorem actual_oriented_corner_bad_mass (hG:G⊆Lv D.X)(hw:∀i:Wset,5<(M i.val).M.R.W)
    (hX:IsOpen X)(Id:DifferentiableOn ℂ ι X)(In:∀z∈X,deriv ι z≠0)
    (Fd:DifferentiableOn ℂ F X)(Fn:∀z∈X,deriv F z≠0)
    {e:ℕ}(he:0<e)(hFib:∀y,((fun z:X=>F z)⁻¹'{y}).encard≤e):
    lm D.X (cornerBadOriented (X:=X) (F:=F) a D M Wset L G A)≤(2*(Wset.card:ℝ≥0∞))*3*(e:ℝ≥0∞):=by
  classical
  let E:=cornerBadOriented (X:=X) (F:=F) a D M Wset L G A
  let T:=Wset×Bool
  let f:Fin (Fintype.card T)≃T:=(Fintype.equivFin T).symm
  let Γ:Fin (Fintype.card T)→Set (Curve Ipar ℂ):=fun j=>physicalCornerFamily a M Wset (f j).1 (f j).2
  have hLoss:=actual_light_bad_mass_of_smooth_gaps D E (fun _ he=>hG he.1)
    (fun _=>X) (fun _=>hX) (fun _=>ι) (fun _=>F) (fun _=>Id) (fun _=>In)
    (fun _=>Fd) (fun _=>Fn) (fun _=>continuousOn_iff_continuous_restrict.mp Id.continuousOn)
    (fun _=>continuousOn_iff_continuous_restrict.mp Fd.continuousOn)
    (fun _=>e) (fun _=>he) (fun _=>hFib) Γ (fun _=>3)
    (fun i=>actual_physical_corner_family_width a M Wset (f i).1 (f i).2 (hw (f i).1))
  have hTests:∀ell∈E,∃i:Fin (Fintype.card T),∃p a':ℝ,a'≠0∧
    MapsTo (fun t:ℝ=>p+t*a') Ipar Ipar∧
    ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar X),
      (∀t∈Ipar,ι (g t)=leaf D ell (p+t*a'))∧
      smoothCurve (F∘g) (Fd.continuousOn.comp gd.continuousOn gm)∈Γ i:=by
    intro ell hE
    obtain ⟨he',g,hg,rev,i,right,u,ud,um,gm,hRel,x,y,h0,h1,hC⟩:=hE
    obtain ⟨hs,hst,ht⟩:=A.bounds ell he' g hg
    have htmap:=actual_oriented_gap_time_maps hs hst ht rev
    have gtd:Differentiable ℝ (orientedGapTime g rev):=by
      unfold orientedGapTime
      fun_prop
    have gd:DifferentiableOn ℝ (orientedLiteralGap D L ell g rev) Ipar:=
      (actual_lifted_leaf_differentiable L (A.complete ell he')).comp gtd.differentiableOn htmap
    refine ⟨f.symm (i,right),orientedGapOffset g rev,orientedGapSlope g rev,
      actual_oriented_gap_slope_ne hst rev,htmap,orientedLiteralGap D L ell g rev,gd,gm,?_,?_⟩
    · intro t ht'
      exact ((L ell.1).endpoint_maps_eq (A.complete ell he' _ (htmap ht'))).2
    · change _∈physicalCornerFamily a M Wset (f (f.symm (i,right))).1 (f (f.symm (i,right))).2
      rw [f.apply_symm_apply]
      exact ⟨u,ud,um,smoothCurve_eqOn (fun r hr=>hRel r hr),x,y,h0,h1,hC⟩
  have hb:=hLoss hTests
  simpa [T,Finset.sum_const,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using hb

end GeneralMultibrot.ActualALPhysicalCornerMass

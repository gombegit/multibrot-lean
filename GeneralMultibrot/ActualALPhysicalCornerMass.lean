/- AL corner exclusion on one actual original measured family:
the bad set is defined by an actual affine source gap and its
actual returned full canonical coordinate reaching a real
corner. W3 is on the true nested inclusion, W4 on the actual
finite regular return. The resulting finite additive cost is
paid only after fixing the bounded satellite lag p≤b^L.
Source-only recovery. -/
module
public import GeneralMultibrot.ActualALLiteralDepthMetricTests
public import GeneralMultibrot.ActualALFullRectangleCornerLoss
public import GeneralMultibrot.CanonicalActualLightGapProjection
public import GeneralMultibrot.ActualALWideSheetAtlas
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal Real BigOperators
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualMeasuredBadLeafWidth GeneralMultibrot.CanonicalActualLightGapProjection
open GeneralMultibrot.CanonicalActualCompleteLiftSegment
open GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.ActualALFullRectangleCornerLoss
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualALPhysicalCornerMass
set_option autoImplicit false
set_option maxHeartbeats 2800000
local notation "Ipar"=>Ioo (0:ℝ) 1

variable {p m:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys Y N P h}(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)
variable (M:∀i,FullMarkedFlower H (a i))(Wset:Finset (Fin m))
def fullCoord (i:Wset):ℂ→ℂ:=P (a i.val).e∘(M i.val).M.R.Φ
theorem actual_fullCoord_diff (i:Wset):DifferentiableOn ℂ (fullCoord a M Wset i) (Bx (M i.val).M.R.W):=
  (H.af (a i.val).e).diff.comp (M i.val).M.R.q.d (M i.val).M.R.q.m
theorem actual_fullCoord_regular (i:Wset):∀z∈Bx (M i.val).M.R.W,deriv (fullCoord a M Wset i) z≠0:=by
  intro z hz
  let R:=(M i.val).M.R
  have hi:InjOn R.Φ (Bx R.W):=fun z hz w hw he=>by rw[←R.q.l _ hz,←R.q.l _ hw,he]
  have hD:deriv (fullCoord a M Wset i) z=deriv (P (a i.val).e) (R.Φ z)*deriv R.Φ z:=
    (((H.af _).diff.differentiableAt ((isOpen_S _).mem_nhds (R.q.m hz))).hasDerivAt.comp z
      (R.q.d.differentiableAt ((isOpen_Bx _).mem_nhds hz)).hasDerivAt).deriv
  rw[hD]
  exact mul_ne_zero ((H.af _).deriv_ne _ (R.q.m hz))
    (TauCeti.deriv_ne_zero_of_injOn R.q.d (isOpen_Bx _) hi hz)

def corner (B:ℝ)(right:Bool)(x y:ℝ):Prop:=
  if right then B-2≤x∨B-2≤y else x≤2∨y≤2

def physicalCornerFamily (i:Wset)(right:Bool):Set (Curve Ipar ℂ):={γ|
  ∃(u:ℝ→ℂ)(ud:DifferentiableOn ℝ u Ipar)(um:MapsTo u Ipar (Bx (M i.val).M.R.W)),
    γ=smoothCurve (fullCoord a M Wset i∘u)
      ((actual_fullCoord_diff a M Wset i).continuousOn.comp ud.continuousOn um)∧
    ∃x y:ℝ,Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))∧
      Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+I))∧corner (M i.val).M.R.W right x y}

/-- Both actual left corners, or both actual right corners, of
one full marked rectangle cost at most 3 physical width. -/
theorem actual_physical_corner_family_width (i:Wset)(right:Bool)(hw:5<(M i.val).M.R.W):
    width volume (physicalCornerFamily a M Wset i right)≤3:=by
  apply actual_AL_physical_rectangle_one_corner_width hw (actual_fullCoord_diff a M Wset i)
    (actual_fullCoord_regular a M Wset i) right
  rintro γ ⟨u,ud,um,he,x,y,hx,hy,hc⟩
  have hLo:Tendsto (fun t=>(u t).im) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa[Function.comp_def] using continuous_im.continuousAt.tendsto.comp hx
  have hHi:Tendsto (fun t=>(u t).im) (𝓝[<] (1:ℝ)) (𝓝 1):=by simpa[Function.comp_def] using continuous_im.continuousAt.tendsto.comp hy
  have hxR:Tendsto (fun t=>(u t).re) (𝓝[>] (0:ℝ)) (𝓝 x):=by simpa[Function.comp_def] using continuous_re.continuousAt.tendsto.comp hx
  have hyR:Tendsto (fun t=>(u t).re) (𝓝[<] (1:ℝ)) (𝓝 y):=by simpa[Function.comp_def] using continuous_re.continuousAt.tendsto.comp hy
  refine ⟨u,ud,um,he,(ev_lo hLo).1,(ev_hi hHi).2,?_⟩
  cases right
  · intro t ht
    rcases hc with h|h
    · exact (ev_lo hxR).1 t (h.trans_lt ht)
    · exact (ev_hi hyR).1 t (h.trans_lt ht)
  · intro t ht
    rcases hc with h|h
    · exact (ev_lo hxR).2 t (ht.trans_le h)
    · exact (ev_hi hyR).2 t (ht.trans_le h)

variable {U X:Set ℂ}{ι F:ℂ→ℂ}
variable (L:∀k,MarkedInitialLift (D.X k) (D.q k) ι U)
variable {Star:Type}(G:Set (Fin m×ℝ))(A:LiteralGaps (Star:=Star) L G)

/-- Exactly the original good labels with a literal actual
returned essential rectangle-coordinate corner event. The
tag membership of this gap may be restricted later to the
actual main-star visits by a subset; this larger mask is
still a finite additive budget. -/
def cornerBad:Set (Fin m×ℝ):={ell|ell∈G∧∃g∈A.gaps ell,
  ∃i:Wset,∃right:Bool,∃(u:ℝ→ℂ),
    DifferentiableOn ℝ u Ipar∧
    MapsTo u Ipar (Bx (M i.val).M.R.W)∧
    MapsTo (fun t:ℝ=>actualLiftedLeaf L ell (g.1+t*(g.2-g.1))) Ipar X∧
    (∀r∈Ipar,F (actualLiftedLeaf L ell (g.1+r*(g.2-g.1)))=fullCoord a M Wset i (u r))∧
    ∃x y:ℝ,Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))∧
      Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+I))∧corner (M i.val).M.R.W right x y}

/-- Actual original-corner mask width, via the affine literal
gap and the actual inclusion. This bound may use the whole
relative degree (fixed-lag additive only), not the multiplicative
S4 auxiliary metric bound. -/
theorem actual_corner_bad_mass (hG:G⊆Lv D.X)(hw:∀i:Wset,5<(M i.val).M.R.W)
    (hX:IsOpen X)(Id:DifferentiableOn ℂ ι X)(In:∀z∈X,deriv ι z≠0)
    (Fd:DifferentiableOn ℂ F X)(Fn:∀z∈X,deriv F z≠0)
    {e:ℕ}(he:0<e)(hFib:∀y,((fun z:X=>F z)⁻¹'{y}).encard≤e):
    lm D.X (cornerBad (X:=X) (F:=F) a D M Wset L G A)≤(2*(Wset.card:ℝ≥0∞))*3*(e:ℝ≥0∞):=by
  classical
  let E:=cornerBad (X:=X) (F:=F) a D M Wset L G A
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
    obtain ⟨he',g,hg,i,right,u,ud,um,gm,hRel,x,y,h0,h1,hC⟩:=hE
    obtain ⟨hs,hst,ht⟩:=A.bounds ell he' g hg
    have ha:0<g.2-g.1:=sub_pos.mpr hst
    have htmap:MapsTo (fun t:ℝ=>g.1+t*(g.2-g.1)) Ipar Ipar:=by
      intro t ht'
      exact ⟨by nlinarith[mul_pos ht'.1 ha],by nlinarith[mul_pos (sub_pos.mpr ht'.2) ha]⟩
    have gd:DifferentiableOn ℝ (fun t:ℝ=>actualLiftedLeaf L ell (g.1+t*(g.2-g.1))) Ipar:=
      (actual_lifted_leaf_differentiable L (A.complete ell he')).comp (by fun_prop) htmap
    refine ⟨f.symm (i,right),g.1,g.2-g.1,ha.ne',htmap,(fun t:ℝ=>actualLiftedLeaf L ell (g.1+t*(g.2-g.1))),gd,gm,?_,?_⟩
    · intro t ht'
      exact ((L ell.1).endpoint_maps_eq (A.complete ell he' _ (htmap ht'))).2
    · change _∈physicalCornerFamily a M Wset (f (f.symm (i,right))).1 (f (f.symm (i,right))).2
      rw[f.apply_symm_apply]
      exact ⟨u,ud,um,smoothCurve_eqOn (fun r hr=>hRel r hr),x,y,h0,h1,hC⟩
  have hb:=hLoss hTests
  simpa [T,Finset.sum_const,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using hb

end GeneralMultibrot.ActualALPhysicalCornerMass

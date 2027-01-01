/-
The literal retained measured H4 family and its selected earlier
prefix registry. Each good original vertical leaf carries one
actual essential proper middle, exact two-end periodic class, seed
and corner condition. Only those chosen prefixes (not arbitrary
truncations) are passed to the actual geometry registry. Their
original transverse labels and terminal heights are recovered by
injectivity of the original physical rectangle.
-/
module
public import GeneralMultibrot.ActualDLPeriodicChartH4
public import GeneralMultibrot.ActualDLSelectedCaseRegistries

@[expose] public section
open Set Filter Topology Function Complex unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S bx_pt)
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualDLExactMiddleCore
open GeneralMultibrot.ActualDLVerticalMeasure
open GeneralMultibrot.ActualDLVerifiedRecordGain
open GeneralMultibrot.ActualDLPhysicalSide
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2300000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Exact selected physical essential gap of one retained original
vertical leaf. Only actual geometric endpoint/class/seed data are
fields; no metric lower bounds or arc registry memberships. -/
structure PeriodicH4GoodGap {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {HS:Sys Y N P h}{HT:Sys Y' N' Q k}{a:Arc P h}{b:Arc Q k}{F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))(M:MarkedFlower HT b)
    {q f:ℂ→ℂ}{D:Set ℂ}(L:MarkedInitialLift (M.R.W-2) q f D)(K:Set ℂ)(x:ℝ) where
  hx:x∈Ioo 0 (M.R.W-2)
  s:ℝ
  t:ℝ
  hs:s∈Ipar
  st:s<t
  ht:t≤1
  p:ℂ
  hp:p∈K
  low:∃ε>0,∃r∈Ipar,∀x'∈Metric.ball x ε,∀v∈Ioc 0 r,linePt x' v∈L.L
  start:Tendsto (targetLeaf q x) (𝓝[>] (0:ℝ)) (𝓝 (f p))
  split:targetLeaf q x s∉Y
  β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J
  middle:∀r∈Ioo (0:I) 1,P a.e (β.path r)=targetLeaf q x (s+(r:ℝ)*(t-s))
  cornerLeft:2≤M.lower (C.b (β.path 0).re)
  cornerRight:M.lower (C.b (β.path 0).re)≤M.R.W-2

variable {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
variable {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
variable {HS:Sys Y N P h}{HT:Sys Y' N' Q k}{a:Arc P h}{b:Arc Q k}{F:ℂ→ℂ}
variable {C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e)}{M:MarkedFlower HT b}
variable {q f:ℂ→ℂ}{D K:Set ℂ}{L:MarkedInitialLift (M.R.W-2) q f D}{T:Set ℝ}

/-- The actual earlier prefixes selected by the SAME retained
good leaf representatives, not all vertical truncations. -/
def selectedH4PrefixFamily
    (G:∀x:T,PeriodicH4GoodGap (HS:=HS) C M L K (x:ℝ)):Set (Curve Ipar ℂ):=
  range fun x:T=>smoothCurve (targetPrefix q x (G x).s)
    (targetPrefix_diff L (G x).hx (G x).hs.1 (G x).hs.2.le).continuousOn

/-- Exact labels and terminal heights of original truncated
vertical curves are unique in the actual embedded rectangle. -/
theorem actual_target_prefix_labels_unique {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}
    (L:MarkedInitialLift B q f D)(qi:InjOn q (Bx B))
    {x y s t:ℝ}(hx:x∈Ioo 0 B)(hy:y∈Ioo 0 B)(hs:s∈Ipar)(ht:t∈Ipar)
    (he:smoothCurve (targetPrefix q x s) (targetPrefix_diff L hx hs.1 hs.2.le).continuousOn=
      smoothCurve (targetPrefix q y t) (targetPrefix_diff L hy ht.1 ht.2.le).continuousOn):
    x=y∧s=t:=by
  let r:Ipar:=⟨1/2,by norm_num⟩
  have he':q (linePt x (s*(1/2)))=q (linePt y (t*(1/2))):=
    congrArg (fun γ:Curve Ipar ℂ=>γ.path r) he
  have hs':s*(1/2)∈Ipar:=⟨by linarith [hs.1],by linarith [hs.2]⟩
  have ht':t*(1/2)∈Ipar:=⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hA:linePt x (s*(1/2))∈Bx B:=GeneralMultibrot.CanonicalQuadCore.bx_pt hx hs'
  have hB:linePt y (t*(1/2))∈Bx B:=GeneralMultibrot.CanonicalQuadCore.bx_pt hy ht'
  have h:=qi hA hB he'
  have hRe:=congrArg Complex.re h
  have hIm:=congrArg Complex.im h
  exact ⟨by simpa [linePt] using hRe,by simp [linePt] at hIm;linarith⟩

/-- Every selected actual original prefix belongs to exactly the
genuine full/failed earlier continuation dichotomy. -/
theorem actual_selected_H4_prefix_family_subset
    {O:Set ℂ}(hO:IsOpen O)(hOD:O⊆D)(hi:InjOn f O)
    (hAS:L.seed=(invFunOn f O)∘q)(hKO:K⊆O)
    (G:∀x:T,PeriodicH4GoodGap (HS:=HS) C M L K (x:ℝ)):
    selectedH4PrefixFamily G⊆failedPrefixFamily L K∪completePrefixFamily L K:=by
  rintro γ ⟨x,rfl⟩
  obtain ⟨A⟩:=actual_truncated_marked_prefix_lift L hO hOD hi hAS (hKO (G x).hp)
    (G x).hx (G x).hs (G x).low (G x).start
  rcases A.outcome with h|h
  · exact Or.inl ⟨x,(G x).s,(G x).hx,(G x).hs,(G x).p,(G x).hp,A,rfl,h⟩
  · exact Or.inr ⟨x,(G x).s,(G x).hx,(G x).hs,(G x).p,(G x).hp,A,rfl,h⟩

/-- Recover the actual retained good leaf from its selected full
source prefix. This lets the geometry use the TRUE H4 endpoint,
not an unmarked arbitrary truncation or unknown transverse x. -/
theorem actual_selected_H4_source_mark
    (qi:InjOn q (Bx (M.R.W-2)))
    (G:∀x:T,PeriodicH4GoodGap (HS:=HS) C M L K (x:ℝ))
    {γ:Curve Ipar ℂ}(hγ:γ∈selectedCompletePrefixSourceFamily L K (selectedH4PrefixFamily G)):
    ∃x:T,∃p∈K,∃A:TruncatedPrefixLift L (G x).hx (G x).hs p,
      γ=smoothCurve A.g A.gd.continuousOn∧A.τ=(G x).s∧
      A.g 1∈D∧f (A.g 1)=targetLeaf q x (G x).s∧
      Tendsto A.g (𝓝[<] (1:ℝ)) (𝓝 (A.g 1)):=by
  obtain ⟨x,s,hx,hs,p,hp,⟨y,hy⟩,A,hcurve,hA⟩:=hγ
  obtain ⟨hxy,hsy⟩:=actual_target_prefix_labels_unique L qi (G y).hx hx (G y).hs hs hy
  subst x
  subst s
  exact ⟨y,p,hp,A,hcurve,hA⟩

/-- Every retained original good leaf supplies the actual H4
series input with its one selected prefix, and exact periodic
chart pulled from the original marked target rectangle. -/
theorem actual_selected_H4_series_family
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (E:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C.T z)=E.T (a.T z))(M:MarkedFlower HT b)
    {q f:ℂ→ℂ}{D K:Set ℂ}(L:MarkedInitialLift (M.R.W-2) q f D)
    {T:Set ℝ}(hT:T⊆Ioo 0 (M.R.W-2))
    (G:∀x:T,PeriodicH4GoodGap (HS:=HS) C M L K (x:ℝ))
    {U:Set ℂ}(hUY:U⊆Y):
    ∀γ∈leafFamily L.qdiff T hT,
      Nonempty (ActualH4SeriesInput M.R.W (periodicH4FullChart C M) U (selectedH4PrefixFamily G) γ):=by
  rintro γ ⟨x,hx,hX,rfl⟩
  let y:T:=⟨x,hx⟩
  let g:=targetLeaf q x
  have gd:=targetLeaf_diff L hX
  have hPrefix:smoothCurve (fun r:ℝ=>g (0+r*((G y).s-0)))
      (actual_H4_leaf_interval_diff gd le_rfl (G y).hs.1 (G y).hs.2.le).continuousOn∈selectedH4PrefixFamily G:=by
    have he:EqOn (fun r:ℝ=>g (0+r*((G y).s-0))) (targetPrefix q x (G y).s) Ipar:=by
      intro r hr
      change targetLeaf q x (0+r*((G y).s-0))=targetLeaf q x ((G y).s*r)
      exact congrArg (targetLeaf q x) (by ring)
    have he':smoothCurve (fun r:ℝ=>g (0+r*((G y).s-0)))
        (actual_H4_leaf_interval_diff gd le_rfl (G y).hs.1 (G y).hs.2.le).continuousOn=
        smoothCurve (targetPrefix q x (G y).s) (targetPrefix_diff L hX (G y).hs.1 (G y).hs.2.le).continuousOn:=smoothCurve_eqOn he
    rw [he']
    exact ⟨y,rfl⟩
  have hW:=actual_periodic_H4_from_proper_gap HS HT a b C E hSq M hUY gd
    (G y).hs (G y).st (G y).ht (G y).split _ hPrefix (G y).β (G y).middle (G y).cornerLeft (G y).cornerRight
  exact hW

/-- Actual selected measured family and actual earlier physical
registry give complete VerifiedRecordData with exact width W−2.
The source core is automatically embedded by the original physical
rectangle and exact periodic return commutation. -/
theorem actual_selected_H4_measured_record
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (E:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C.T z)=E.T (a.T z))(M:MarkedFlower HT b)(hW:5<M.R.W)
    {q f:ℂ→ℂ}{D K:Set ℂ}(L:MarkedInitialLift (M.R.W-2) q f D)
    (qi:InjOn q (Bx (M.R.W-2)))(hBase:∀w∈Bx (M.R.W-2),q w=Q b.e (M.R.Φ (w+1)))
    {T:Set ℝ}(hT:T⊆Ioo 0 (M.R.W-2))(hMeas:MeasurableSet T)
    (G:∀x:T,PeriodicH4GoodGap (HS:=HS) C M L K (x:ℝ))
    {δ B₀ V:ℝ}{n Dmax m:ℕ}(hMass:ENNReal.ofReal ((1-2*δ)*(M.R.W-2))≤volume T)
    (Z:Set (Curve Ipar ℂ))(A:Fin n→Set (Curve Ipar ℂ))
    (hPrior:∀γ∈selectedH4PrefixFamily G,∃r∈Z∪⋃i,A i,Subcurve γ r)
    (hA:∀i,width volume (A i)≤ENNReal.ofReal (sideConstant Dmax m*(B₀+1)))
    (hZ:width volume Z≤ENNReal.ofReal (V*(B₀+1))):
    Nonempty (VerifiedRecordData (M.R.W-2) B₀ δ n Dmax m V):=by
  obtain ⟨Ld,Lm,hComm,Li⟩:=actual_periodic_H4_chart HS HT a b C M qi hBase
  obtain ⟨U,R,S',hU,H,hCore⟩:=actual_core_physical_rect (show 2<M.R.W by linarith) Ld Li
  have hUY:U⊆Y:=by rw [hU];rintro _ ⟨z,hz,rfl⟩;exact Lm (centralDomain_sub _ hz)
  have hH4:=actual_selected_H4_series_family HS HT a b C E hSq M L hT G hUY
  let Φ:=leafFamily L.qdiff T hT
  have hWidth:width volume Φ=volume T:=actual_smooth_leaf_width L.qdiff qi T hT hMeas
  have hMass':ENNReal.ofReal ((1-2*δ)*(M.R.W-2))≤width volume Φ:=by rw [hWidth];exact hMass
  exact actual_registry_record_data H Φ Z A hMass'
    (actual_H4_series_registry_paths hW Ld H hCore Z A _ Φ hPrior hH4) hA hZ

end GeneralMultibrot.ActualDLRealAttachment

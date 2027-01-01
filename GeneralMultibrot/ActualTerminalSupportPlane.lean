/- True measurable physical supports of selected terminal subfamilies.
The actual measurable normalized leaf/time terminal set is carried by
the actual injective holomorphic chart, not an abstract support field. -/
module
public import GeneralMultibrot.ActualMeasurableTerminalDomains
public import GeneralMultibrot.ActualClosedHarmonicOverlap

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualMeasurableTerminalDomains GeneralMultibrot.ActualPlanarHarmonicSys
open GeneralMultibrot.ActualAnnularTransverseOverlap GeneralMultibrot.ActualMeasuredAnnularLeaves
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualClosedHarmonicStrip
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualMeasuredVerticalWidth GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualTerminalSupportPlane
set_option maxHeartbeats 9000000

abbrev Λ:=Ico (0:ℝ) 1

/-- Literal physical union of the open terminal segments. -/
def terminalSupport {Isl:Type} {A:Arch ℂ Isl} (Z:Sys A Λ) (E:Set Λ) (j:ℕ):Set ℂ:=
  {z|∃x∈E,∃t∈Ioo (Z.c x (Z.M x j-1)) (Z.d x (Z.M x j-1)),Z.γ x t=z}

/-- The actual terminal family support is measurable after the true
angular seam is omitted, from the exact measurable contact domain. -/
theorem actual_terminal_support_measurable {Isl:Type} [Finite Isl] {A:Arch ℂ Isl}
    (Z:Sys A Λ) {V K:Set ℂ} (C:RingCoordinates V K) {F:ℂ→ℂ}
    (hFc:ContinuousOn F (closedStrip C.h)) (hFE:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h))
    (hγ:∀x t,Z.γ x t=closedLeaf F C.h x t)
    (hWalk:∀x,Wk A (Z.v x) (Z.len x) (Z.γ x) (Z.c x) (Z.d x))
    (hEnds:∀x,Z.c x 0=0∧Z.d x (Z.len x-1)=C.h)
    (E:Set Λ) (hE:MeasurableSet E) (hSeam:∀x∈E,0<(x:ℝ))
    {j:ℕ} (hj:1≤j) (J:Isl) (hHit:∀x∈E,Z.Hits x j)
    (hLabel:∀x∈E,Z.v x (Z.M x j)=some J):
    MeasurableSet (terminalSupport Z E j):=by
  classical
  let h:=C.h
  have hh:0<h:=C.chart.af.h_pos
  have hCl:Continuous (fun p:Λ×↥(Icc (0:ℝ) h)=>Z.γ p.1 p.2):=by
    have he:(fun p:Λ×↥(Icc (0:ℝ) h)=>Z.γ p.1 p.2)=(fun p:Λ×↥(Icc (0:ℝ) h)=>closedLeaf F h p.1 p.2):=funext fun p=>hγ _ _
    rw [he];exact GeneralMultibrot.ActualMeasurableHittingTime.closed_leaf_joint_continuous hFc
  let T:Set (Λ×ℝ):={p|p.1∈E∧p.2∈Ioo (Z.c p.1 (Z.M p.1 j-1)) (Z.d p.1 (Z.M p.1 j-1))}
  have hT:MeasurableSet T:=actual_terminal_domain_measurable Z hh hWalk hEnds hCl E hE hj J hHit hLabel
  let a:=1/h
  let W:=Bx a
  have hW:IsOpen W:=isOpen_Bx a
  have hx(z:W):h*(z:ℂ).re∈Ioo (0:ℝ) 1:=by
    refine ⟨mul_pos hh z.2.1.1,?_⟩
    exact mul_comm h _ ▸ ((lt_div_iff₀ hh).1 z.2.1.2)
  let φ:W→Λ×ℝ:=fun z=>(⟨h*(z:ℂ).re,⟨(hx z).1.le,(hx z).2⟩⟩,h*(z:ℂ).im)
  have hφ:Continuous φ:=by
    apply Continuous.prodMk
    · exact (continuous_const.mul (continuous_re.comp continuous_subtype_val)).subtype_mk _
    · exact continuous_const.mul (continuous_im.comp continuous_subtype_val)
  let S:Set ℂ:=Subtype.val '' (φ ⁻¹' T)
  have hSm:MeasurableSet S:=(MeasurableEmbedding.subtype_coe hW.measurableSet).measurableSet_image.2 (hT.preimage hφ.measurable)
  have hS:S⊆W:=by rintro z ⟨w,hw,rfl⟩;exact w.2
  obtain ⟨Qd,Qi⟩:=actual_annular_window_embedding C
  have hImage:MeasurableSet (annularWindow C '' S):=hSm.image_of_continuousOn_injOn (Qd.continuousOn.mono hS) (Qi.mono hS)
  have hTime(x:Λ)(hx:x∈E)(t:ℝ)(ht:t∈Ioo (Z.c x (Z.M x j-1)) (Z.d x (Z.M x j-1))):t∈Ioo 0 h:=by
    have hM:0<Z.M x j:=hit_pos hj (hHit x hx).ex
    have hML:Z.M x j≤Z.len x:=by obtain ⟨n,hn,hcount⟩:=hHit x hx;exact (hit_le hcount).trans hn
    have H:=(hWalk x).c_last (n:=Z.M x j-1) (by omega:Z.M x j-1<Z.len x)
    rw [(hEnds x).1,(hEnds x).2] at H
    exact ⟨H.1.trans_lt ht.1,ht.2.trans_le H.2⟩
  have hPoint(z:W):annularWindow C z=Z.γ (φ z).1 (φ z).2:=by
    have he:(z:ℂ)=((z:ℂ).re:ℂ)+((z:ℂ).im:ℂ)*I:=by apply Complex.ext <;> simp
    rw [show annularWindow C z=measuredLeaf C (h*(z:ℂ).re) (z:ℂ).im from by rw [←window_eq_leaf,←he]]
    have H:=measuredLeaf_eq_closedLeaf C hFE (h*(z:ℂ).re) z.2.2
    exact H.trans (hγ (φ z).1 (φ z).2).symm
  have hEqual:terminalSupport Z E j=annularWindow C '' S:=by
    ext z;constructor
    · rintro ⟨x,hxE,t,ht,rfl⟩
      have ht':t∈Ioo 0 h:=hTime x hxE t ht
      have hu:(x:ℝ)/h∈Ioo 0 a:=⟨div_pos (hSeam x hxE) hh,(div_lt_div_iff_of_pos_right hh).2 x.2.2⟩
      have hv:t/h∈Ioo 0 1:=⟨div_pos ht'.1 hh,(div_lt_one hh).2 ht'.2⟩
      let w:W:=⟨((↑((x:ℝ)/h):ℂ))+((↑(t/h):ℂ))*I,bx_pt hu hv⟩
      have he:φ w=(x,t):=by
        apply Prod.ext
        · apply Subtype.ext;change h*(w:ℂ).re=(x:ℝ)
          simp [w,mul_div_cancel₀ _ hh.ne']
        · change h*(w:ℂ).im=t
          simp [w,mul_div_cancel₀ _ hh.ne']
      refine ⟨w,⟨w,?_ ,rfl⟩,?_⟩
      · change φ w∈T;rw [he];exact ⟨hxE,ht⟩
      · rw [hPoint w,he]
    · rintro ⟨w,⟨u,hu,rfl⟩,rfl⟩
      have H:φ u∈T:=hu
      exact ⟨(φ u).1,H.1,(φ u).2,H.2,(hPoint u).symm⟩
  rw [hEqual]
  exact hImage

/-- The physical normalized terminal curve within the actual annular
leaf. Both endpoint times are genuine Wk arrivals/departures. -/
def terminalLeaf {Isl:Type} {A:Arch ℂ Isl} (Z:Sys A Λ) {V K:Set ℂ} (C:RingCoordinates V K)
    (j:ℕ) (x:Λ):ℝ→ℂ:=
  fun t=>measuredLeaf C x ((Z.c x (Z.M x j-1)+t*(Z.d x (Z.M x j-1)-Z.c x (Z.M x j-1)))/C.h)

/-- Every genuine selected terminal leaf is actually differentiable
on the full open real parameter interval and is precisely the physical
subsegment in Sys at the corresponding affine time. -/
theorem terminal_leaf_geometry {Isl:Type} {A:Arch ℂ Isl} (Z:Sys A Λ)
    {V K:Set ℂ} (C:RingCoordinates V K) {F:ℂ→ℂ}
    (hFE:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h)) (hγ:∀x t,Z.γ x t=closedLeaf F C.h x t)
    (hDom:∀x,Z.dom x=Icc 0 C.h) (hEnds:∀x,Z.c x 0=0)
    {j:ℕ} (hj:1≤j) {x:Λ} (hHit:Z.Hits x j):
    DifferentiableOn ℝ (terminalLeaf Z C j x) Ipar∧
      EqOn (terminalLeaf Z C j x) (fun t=>Z.γ x (Z.c x (Z.M x j-1)+t*(Z.d x (Z.M x j-1)-Z.c x (Z.M x j-1)))) Ipar:=by
  let h:=C.h
  have hh:0<h:=C.chart.af.h_pos
  let p:=Z.c x (Z.M x j-1)
  let q:=Z.d x (Z.M x j-1)
  have hpq:p<q:=(hHit.last hj).1
  have hSub:Icc p q⊆Icc 0 h:=by
    rw [←hDom x];exact (hHit.last hj).2.trans (Z.sub x j hj hHit)
  have hp:0≤p:=(hSub ⟨le_rfl,hpq.le⟩).1
  have hq:q≤h:=(hSub ⟨hpq.le,le_rfl⟩).2
  let τ:ℝ→ℝ:=fun t=>(p+t*(q-p))/h
  have hτ(t:ℝ)(ht:t∈Ipar):τ t∈Ipar:=by
    have hLo:p<p+t*(q-p):=by nlinarith [mul_pos ht.1 (sub_pos.mpr hpq)]
    have hHi:p+t*(q-p)<q:=by nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hpq)]
    exact ⟨div_pos (hp.trans_lt hLo) hh,(div_lt_one hh).2 (hHi.trans_le hq)⟩
  refine ⟨(measuredLeaf_differentiable C x).comp (by change DifferentiableOn ℝ τ Ipar;unfold τ;fun_prop) (fun t ht=>hτ t ht),?_⟩
  intro t ht
  have H:=measuredLeaf_eq_closedLeaf C hFE x (hτ t ht)
  change measuredLeaf C x (τ t)=closedLeaf F h x (h*τ t) at H
  rw [show h*τ t=p+t*(q-p) from by unfold τ;rw [mul_div_cancel₀ _ hh.ne']] at H
  exact H.trans (hγ x (p+t*(q-p))).symm

/-- Literal selected terminal smooth family (no width value assigned). -/
def terminalFamily {Isl:Type} {A:Arch ℂ Isl} (Z:Sys A Λ) {V K:Set ℂ} (C:RingCoordinates V K)
    (E:Set Λ) (j:ℕ):Set (Curve Ipar ℂ):=
  {γ|∃x∈E,∃gd:DifferentiableOn ℝ (terminalLeaf Z C j x) Ipar,γ=smoothCurve (terminalLeaf Z C j x) gd.continuousOn}


/-- Every literal selected smooth terminal path stays in its exact
measurable physical support, with no closure of the support needed. -/
theorem actual_terminal_family_supported {Isl:Type} {A:Arch ℂ Isl} (Z:Sys A Λ)
    {V K:Set ℂ} (C:RingCoordinates V K) {F:ℂ→ℂ}
    (hFE:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h)) (hγ:∀x t,Z.γ x t=closedLeaf F C.h x t)
    (hDom:∀x,Z.dom x=Icc 0 C.h) (hEnds:∀x,Z.c x 0=0)
    (E:Set Λ) {j:ℕ} (hj:1≤j) (hHit:∀x∈E,Z.Hits x j)
    {g:Curve Ipar ℂ} (hg:g∈terminalFamily Z C E j) (t:Ipar):
    g.path t∈terminalSupport Z E j:=by
  obtain ⟨x,hx,gd,rfl⟩:=hg
  have H:=terminal_leaf_geometry Z C hFE hγ hDom hEnds hj (hHit x hx)
  let p:=Z.c x (Z.M x j-1)
  let q:=Z.d x (Z.M x j-1)
  have hpq:p<q:=((hHit x hx).last hj).1
  refine ⟨x,hx,p+(t:ℝ)*(q-p),?_ ,?_⟩
  · exact ⟨by nlinarith [mul_pos t.2.1 (sub_pos.mpr hpq)],by nlinarith [mul_pos (sub_pos.mpr t.2.2) (sub_pos.mpr hpq)]⟩
  · exact (H.2 t.2).symm

/-- Any two different terminal indices on one actual embedded leaf
have disjoint open time intervals. -/
theorem actual_terminal_intervals_disjoint {Isl:Type} {A:Arch ℂ Isl} (Z:Sys A Λ)
    (x:Λ) {i j:ℕ} (hi:1≤ i) (hij:i<j) (hHit:Z.Hits x j):
    Disjoint (Ioo (Z.c x (Z.M x i-1)) (Z.d x (Z.M x i-1)))
      (Ioo (Z.c x (Z.M x j-1)) (Z.d x (Z.M x j-1))):=by
  have w:=hHit.wk (by omega:1≤j)
  have hM:Z.M x i<Z.M x j:=hit_lt_hit hij hHit.ex
  have hMi:0<Z.M x i:=hit_pos hi (hHit.mono hij.le).ex
  have hA:Z.d x (Z.M x i-1)≤Z.c x (Z.M x i):=by
    simpa only [Nat.sub_add_cancel hMi] using w.le (Z.M x i-1) (by omega)
  have hB:Z.c x (Z.M x i)≤Z.c x (Z.M x j-1):=w.c_mono (by omega) (by have :=w.pos;omega)
  exact disjoint_left.2 fun t ht hu=>not_lt_of_ge (hA.trans hB) (hu.1.trans ht.2)

/-- Same actual annulus system: distinct first-hit columns, or disjoint
selected route sets, have genuinely disjoint physical supports by the
actual injective holomorphic leaf/time map. -/
theorem actual_same_system_terminal_disjoint {Isl:Type} {A:Arch ℂ Isl} (Z:Sys A Λ)
    (E E':Set Λ) {i j:ℕ} (hi:1≤ i) (hj:1≤j)
    (hE:∀x∈E,Z.Hits x i) (hE':∀x∈E',Z.Hits x j)
    (hSep:i≠j∨Disjoint E E'):
    Disjoint (terminalSupport Z E i) (terminalSupport Z E' j):=by
  apply disjoint_left.2
  intro z hz hz'
  obtain ⟨x,hx,t,ht,he⟩:=hz
  obtain ⟨y,hy,u,hu,he'⟩:=hz'
  have hT:t∈Z.dom x:=Z.sub x i hi (hE x hx) (((hE x hx).last hi).2 (Ioo_subset_Icc_self ht))
  have hU:u∈Z.dom y:=Z.sub y j hj (hE' y hy) (((hE' y hy).last hj).2 (Ioo_subset_Icc_self hu))
  have hPair:(x,t)=(y,u):=Z.inj (show (x,t)∈{w|w.2∈Z.dom w.1} from hT)
    (show (y,u)∈{w|w.2∈Z.dom w.1} from hU) (he.trans he'.symm)
  obtain rfl:=congrArg Prod.fst hPair
  obtain rfl:=congrArg Prod.snd hPair
  rcases hSep with h|h
  · rcases lt_trichotomy i j with hlt|he|hlt
    · exact disjoint_left.1 (actual_terminal_intervals_disjoint Z x hi hlt (hE' x hy)) ht hu
    · exact h he
    · exact disjoint_left.1 (actual_terminal_intervals_disjoint Z x hj hlt (hE x hx)) hu ht
  · exact disjoint_left.1 h hx hy

end GeneralMultibrot.ActualTerminalSupportPlane

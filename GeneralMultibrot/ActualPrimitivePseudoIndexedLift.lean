/- Actual Borel lifted field directly on true canonical measured coordinate subtype; exact Q.W.coord re-associates the leaf labels. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField
public import GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
open GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift GeneralMultibrot.ActualPrimitiveNormalizedLeaf
open GeneralMultibrot.ActualPrimitiveMeasuredInclusion GeneralMultibrot.ActualPrimitivePseudoCertifiedMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoMeasurableLiftPatching GeneralMultibrot.ActualPrimitivePseudoVerticalInitialSamples
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts GeneralMultibrot.ActualPrimitivePseudoVerticalCoverLiftContinuity
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
open GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField
namespace GeneralMultibrot.ActualPrimitivePseudoIndexedLift
set_option maxHeartbeats 3600000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]
abbrev Cell (Q':PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq) := ↥(goodHorizontal D.X Q'.W.J₀ Q'.W.Ebad)
local notation "L₀"=>Cell Q

def planePoint (z:ℝ×ℝ):ℂ:=(z.1:ℂ)+(z.2:ℂ)*Complex.I
theorem plane_point_continuous:Continuous planePoint:=by unfold planePoint;fun_prop

def rectangleDomain (_Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq) (j:Fin m):Set (ℝ×ℝ):=planePoint ⁻¹' GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X j)∩(D.q j ∘ planePoint) ⁻¹' (GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) _Q.O.outer)
theorem rectangle_domain_open (j:Fin m):IsOpen (rectangleDomain Q j):=by
  have hE:IsOpen E₀:=
    sourceOpen (τ:=τ) Q.O.outer hd
  have hB:IsOpen (GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X j)):=isOpen_Bx _
  have hR:IsOpen (GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X j)∩(D.q j) ⁻¹' E₀):=
    (D.rect.hol j).continuousOn.isOpen_inter_preimage hB hE
  exact hR.preimage plane_point_continuous

def sourceMap (j:Fin m):C(rectangleDomain Q j,E₀):=
  ⟨fun z=>⟨D.q j (planePoint z.val),z.property.2⟩,
    ((D.rect.hol j).continuousOn.comp_continuous (plane_point_continuous.comp continuous_subtype_val)
      (fun z:rectangleDomain Q j=>z.property.1)).subtype_mk _⟩

def xy (ℓ:L₀)(t:ℝ):ℝ×ℝ:=(ℓ.val.2,t)
def idx (ℓ:L₀):Fin m:=ℓ.val.1
theorem actual_xy_leaf (ℓ:L₀)(t:ℝ):D.q (idx Q ℓ) (planePoint (xy Q ℓ t))=Q.W.data.g (Q.W.coord.symm ℓ) t:=by
  rw [Q.W.leaf_eq,Q.W.coord.apply_symm_apply]
  rfl
theorem actual_xy_in_rect (ℓ:L₀){t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    planePoint (xy Q ℓ t)∈GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X (idx Q ℓ)):=by
  have hL:ℓ.val.2∈Ioo 0 (D.X (idx Q ℓ)):=
    (actual_good_horizontal_mass D.rect.nonneg Q.W.J₀ Q.W.Ebad Q.W.Em Q.W.En).2.1 ℓ.property
  change (planePoint (xy Q ℓ t)).re∈Ioo 0 _ ∧ (planePoint (xy Q ℓ t)).im∈Ioo 0 1
  simpa [planePoint,xy] using And.intro hL ht

/-- Literal retained prefix is contained in the checked Borel
initial component, not just in a set of points in regular source. -/
theorem actual_prefix_xy (ℓ:Q.W.data.Leaf)(t:ℝ)(ht:t∈Ioo (0:ℝ) (stop Q ℓ)):
    xy Q (Q.W.coord ℓ) t∈initialDomain (rectangleDomain Q (idx Q (Q.W.coord ℓ))):=by
  apply actual_prefix_in_initial_domain _ ht.1
  intro s hs
  have hS:s∈Ioo (0:ℝ) (stop Q ℓ):=⟨hs.1,hs.2.trans_lt ht.2⟩
  have hStop:stop Q ℓ<1:=(stop_bounds Q ℓ).2
  refine ⟨actual_xy_in_rect Q (Q.W.coord ℓ) ⟨hs.1,hS.2.trans hStop⟩,?_⟩
  change D.q (idx Q (Q.W.coord ℓ)) (planePoint (xy Q (Q.W.coord ℓ) s))∈E₀
  rw [actual_xy_leaf,Q.W.coord.symm_apply_apply]
  exact actual_prefix_mem Q ℓ s hS


variable {S:Type*}[TopologicalSpace S][MeasurableSpace S][BorelSpace S]
variable {F:S→↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)}{e:ℕ}(hF:IsCoveringMap F)
variable (T:ℕ→Chart F e)
variable (hT:∀z:↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer),∃k,z∈(T k).U)

theorem actual_rectangle_base (j:Fin m)(v:initialDomain (rectangleDomain Q j)):
    (baseValue (rectangleDomain Q j) (sourceMap Q j) v).val=D.q j (planePoint v.val):=rfl

theorem actual_rectangle_box (j:Fin m)(v:initialDomain (rectangleDomain Q j)):
    planePoint v.val∈GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X j):=by
  obtain ⟨k,_,h⟩:=mem_iUnion.1 v.property
  have he:=h 1
  have hv:v.val∈rectangleDomain Q j:=by simpa [affine] using he
  exact hv.1

/-- The generic indexed covering lifts give true measured positions
on every actual physical canonical rectangle. -/
def actualField : domain (n:=e) (rectangleDomain Q)→S:=by
  let ff:(j:Fin m)→C(rectangleDomain Q j,↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)):=
    fun j=>sourceMap (d:=d) (p:=p) (τ:=τ) (c:=c) (φ:=φ) (U:=U) Q j
  exact GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField.field
    (X:=↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)) (Y:=S) (m:=m) (n:=e) (P:=F)
    hF (rectangleDomain Q) ff T hT

theorem actual_field_measurable:Measurable (actualField Q hF T hT):=
  GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField.field_measurable
    (X:=↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)) (Y:=S) (m:=m) (n:=e) (P:=F)
    hF (rectangleDomain Q) (sourceMap (d:=d) (p:=p) (τ:=τ) (c:=c) (φ:=φ) (U:=U) Q) T hT
    (rectangle_domain_open Q)

theorem actual_field_projection (z:domain (n:=e) (rectangleDomain Q)):
    (F (actualField Q hF T hT z)).val=D.q z.val.1.1 (planePoint z.val.2):=by
  have he:F (actualField Q hF T hT z)=
      baseValue (rectangleDomain Q z.val.1.1) (sourceMap Q z.val.1.1) ⟨z.val.2,z.property⟩:=
    GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField.field_projection
      (X:=↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)) (Y:=S) (m:=m) (n:=e) (P:=F)
      hF (rectangleDomain Q) (sourceMap (d:=d) (p:=p) (τ:=τ) (c:=c) (φ:=φ) (U:=U) Q) T hT z
  exact (congrArg Subtype.val he).trans (actual_rectangle_base Q z.val.1.1 ⟨z.val.2,z.property⟩)

/-- Actual canonical embedded rectangle geometry and genuine fiber
bijection prove global physical lift injectivity. -/
theorem actual_field_injective:Function.Injective (actualField Q hF T hT):=by
  apply GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField.base_inj_field_inj
    (X:=↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)) (Y:=S) (m:=m) (n:=e) (P:=F)
    hF (rectangleDomain Q) (sourceMap (d:=d) (p:=p) (τ:=τ) (c:=c) (φ:=φ) (U:=U) Q) T hT
  intro i j v w he
  have he0:(baseValue (rectangleDomain Q i) (sourceMap Q i) v).val=
      (baseValue (rectangleDomain Q j) (sourceMap Q j) w).val:=congrArg Subtype.val he
  have he':D.q i (planePoint v.val)=D.q j (planePoint w.val):=
    (actual_rectangle_base Q i v).symm.trans (he0.trans (actual_rectangle_base Q j w))
  have hi:=actual_rectangle_box Q i v
  have hj:=actual_rectangle_box Q j w
  have hI:i=j:=by
    by_contra hn
    exact disjoint_left.1 (D.rect.disj _ _ hn) ⟨_,hi,rfl⟩ ⟨_,hj,he'.symm⟩
  subst j
  have hP:=D.rect.inj i hi hj he'
  have hRe:=congrArg Complex.re hP
  have hIm:=congrArg Complex.im hP
  exact ⟨rfl,Prod.ext (by simpa [planePoint] using hRe) (by simpa [planePoint] using hIm)⟩

/-- The exact actual CertifiedMeasuredData coordinate enters the
same full initial lifted domain at every retained physical height
and for every actual factor label. -/
theorem actual_prefix_in_indexed_domain (ℓ:Q.W.data.Leaf)(i:Fin e)(t:ℝ)
    (ht:t∈Ioo (0:ℝ) (stop Q ℓ)):
    ((idx Q (Q.W.coord ℓ),i),xy Q (Q.W.coord ℓ) t)∈domain (n:=e) (rectangleDomain Q):=
  actual_prefix_xy Q ℓ t ht

end GeneralMultibrot.ActualPrimitivePseudoIndexedLift

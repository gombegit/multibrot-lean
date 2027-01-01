/- Generic finite collection of actual physical rectangle
coordinates with their checked Borel finite covering lifts. The
index and the real coordinate are ordinary explicit finite-product
types, avoiding any dependent Leaf measure instance. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoMeasurableLiftPatching
@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts
open GeneralMultibrot.ActualPrimitivePseudoVerticalInitialSamples
open GeneralMultibrot.ActualPrimitivePseudoVerticalCoverLiftContinuity
open GeneralMultibrot.ActualPrimitivePseudoMeasurableLiftPatching
namespace GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField
set_option maxHeartbeats 2200000
set_option Elab.async false
variable {m n:ℕ}{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
variable [MeasurableSpace X][BorelSpace X][MeasurableSpace Y][BorelSpace Y]
variable {P:Y→X}(hP:IsCoveringMap P)
variable (Ω:Fin m→Set (ℝ×ℝ))(f:∀j,C(Ω j,X))
variable (T:ℕ→Chart P n)(hT:∀z:X,∃k,z∈(T k).U)
local notation "V"=>(Fin m×Fin n)×(ℝ×ℝ)

def domain : Set V:={z|z.2∈initialDomain (Ω z.1.1)}
theorem domain_measurable (hΩ:∀j,IsOpen (Ω j)):MeasurableSet (domain (n:=n) Ω):=by
  have he:domain (n:=n) Ω=⋃j:Fin m,{z:V|z.1.1=j}∩Prod.snd ⁻¹' initialDomain (Ω j):=by
    ext z
    constructor
    · intro hz;exact mem_iUnion.2 ⟨z.1.1,rfl,hz⟩
    · intro hz
      obtain ⟨j,hj,h⟩:=mem_iUnion.1 hz
      change z.1.1=j at hj
      change z.2∈initialDomain (Ω z.1.1)
      rwa [hj]
  rw [he]
  exact MeasurableSet.iUnion fun j=>((measurableSet_singleton j).preimage (measurable_fst.comp measurable_fst)).inter
    ((initial_domain_measurable _ (hΩ j)).preimage measurable_snd)

def field (z:domain (n:=n) Ω):Y:=
  globalLift hP (Ω z.val.1.1) (f z.val.1.1) T hT z.val.1.2 ⟨z.val.2,z.property⟩

theorem field_projection (z:domain (n:=n) Ω):
    P (field hP Ω f T hT z)=baseValue (Ω z.val.1.1) (f z.val.1.1) ⟨z.val.2,z.property⟩:=
  global_lift_projection hP _ _ T hT _ _

def cell (j:Fin m):Set (domain (n:=n) Ω):={z|z.val.1.1=j}
theorem cell_measurable (j:Fin m):MeasurableSet (cell (n:=n) Ω j):=
  (measurableSet_singleton j).preimage (measurable_fst.comp (measurable_fst.comp measurable_subtype_coe))

def cellParam (j:Fin m)(z:cell (n:=n) Ω j):initialDomain (Ω j):=
  ⟨z.val.val.2,by
    have h:=z.val.property
    change z.val.val.2∈initialDomain (Ω z.val.val.1.1) at h
    rw [z.property] at h
    exact h⟩

theorem cell_param_measurable (j:Fin m):Measurable (cellParam (n:=n) Ω j):=
  (measurable_snd.comp (measurable_subtype_coe.comp measurable_subtype_coe)).subtype_mk

theorem field_on_cell (j:Fin m)(z:cell (n:=n) Ω j):
    field hP Ω f T hT z.val=
      globalLift hP (Ω j) (f j) T hT z.val.val.1.2 (cellParam Ω j z):=by
  rcases z with ⟨z,hz⟩
  change z.val.1.1=j at hz
  subst j
  rfl

section GenericGluing
-- These are arbitrary Borel functions on the indexed subtypes.
-- Keeping the actual path-lift constructions out of the Borel
-- gluing proof prevents elaboration from reducing the enormous
-- choice-based globalLift definition.
variable (g:∀j:Fin m,Fin n×initialDomain (Ω j)→Y)
def glue (z:domain (n:=n) Ω):Y:=
  g z.val.1.1 (z.val.1.2,⟨z.val.2,z.property⟩)

def toCell (j:Fin m)(z:cell (n:=n) Ω j):Fin n×initialDomain (Ω j):=
  (z.val.val.1.2,cellParam Ω j z)

theorem toCell_measurable (j:Fin m):Measurable (toCell (n:=n) Ω j):=by
  let idx:cell (n:=n) Ω j→Fin n:=fun z=>z.val.val.1.2
  have hc1:Measurable (Subtype.val : cell (n:=n) Ω j→domain (n:=n) Ω):=measurable_subtype_coe
  have hc2:Measurable (Subtype.val : domain (n:=n) Ω→V):=measurable_subtype_coe
  have hfst:Measurable (Prod.fst : V→Fin m×Fin n):=measurable_fst
  have hsnd:Measurable (Prod.snd : Fin m×Fin n→Fin n):=measurable_snd
  have hi:Measurable idx:=hsnd.comp (hfst.comp (hc2.comp hc1))
  exact hi.prodMk (cell_param_measurable (n:=n) Ω j)

theorem glue_on_cell (j:Fin m)(z:cell (n:=n) Ω j):
    glue Ω g z.val=g j (toCell Ω j z):=by
  rcases z with ⟨z,hz⟩
  change z.val.1.1=j at hz
  subst j
  rfl

theorem glue_measurable (hg:∀j,Measurable (g j)):Measurable (glue Ω g):=by
  intro B hB
  let E:(j:Fin m)→Set (cell (n:=n) Ω j):=fun j=>(g j∘toCell Ω j)⁻¹' B
  have hE(j:Fin m):MeasurableSet (E j):=((hg j).comp (toCell_measurable Ω j)) hB
  have he:(glue Ω g) ⁻¹' B=⋃j:Fin m,(↑) '' E j:=by
    ext z
    constructor
    · intro hz
      let w:cell (n:=n) Ω z.val.1.1:=⟨z,rfl⟩
      have hw:w∈E z.val.1.1:=by change g z.val.1.1 (toCell Ω z.val.1.1 w)∈B;rw [←glue_on_cell Ω g];exact hz
      exact mem_iUnion.2 ⟨z.val.1.1,w,hw,rfl⟩
    · intro hz
      obtain ⟨j,hj⟩:=mem_iUnion.1 hz
      obtain ⟨v,hv,hev⟩:=hj
      change glue Ω g z∈B
      rw [←hev,glue_on_cell]
      exact hv
  rw [he]
  exact MeasurableSet.iUnion fun j=>(MeasurableEmbedding.subtype_coe (cell_measurable (n:=n) Ω j)).measurableSet_image.2 (hE j)
end GenericGluing

attribute [local irreducible] globalLift in
theorem field_measurable (hΩ:∀j,IsOpen (Ω j)):Measurable (field hP Ω f T hT):=by
  let g:(j:Fin m)→Fin n×initialDomain (Ω j)→Y:=
    fun j v=>globalLift hP (Ω j) (f j) T hT v.1 v.2
  have hg(j:Fin m):Measurable (g j):=
    measurable_from_prod_countable_right fun i=>global_lift_measurable hP (Ω j) (f j) T hT (hΩ j) i
  have he:field hP Ω f T hT=glue Ω g:=rfl
  rw [he]
  exact glue_measurable Ω g hg

theorem base_inj_field_inj (hInj:∀(i j:Fin m)(v:initialDomain (Ω i))(w:initialDomain (Ω j)),
      baseValue (Ω i) (f i) v=baseValue (Ω j) (f j) w→i=j∧v.val=w.val):
    Function.Injective (field hP Ω f T hT):=by
  rintro ⟨⟨⟨i,a⟩,v⟩,hv⟩ ⟨⟨⟨j,b⟩,w⟩,hw⟩ he
  let z:domain (n:=n) Ω:=⟨((i,a),v),hv⟩
  let z':domain (n:=n) Ω:=⟨((j,b),w),hw⟩
  have hEq:P (field hP Ω f T hT z)=P (field hP Ω f T hT z'):=congrArg P he
  have hEq':baseValue (Ω i) (f i) ⟨v,hv⟩=baseValue (Ω j) (f j) ⟨w,hw⟩:=
    (field_projection hP Ω f T hT z).symm.trans (hEq.trans (field_projection hP Ω f T hT z'))
  obtain ⟨hij,hvw⟩:=hInj i j ⟨v,hv⟩ ⟨w,hw⟩ hEq' 
  dsimp at hvw
  subst j;subst w
  have hab:a=b:=by
    apply (global_lift_bijective hP (Ω i) (f i) T hT ⟨v,hv⟩).1
    apply Subtype.ext
    exact he
  subst b
  rfl

end GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField

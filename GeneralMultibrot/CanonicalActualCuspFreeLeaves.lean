/-
Private general-degree Multibrot. AL4.3 null bad endpoint and
cusp leaves, for actual bounded canonical measured rectangles.
Finite physical arclength proves a.e. true completed physical
leaf; elementary annular point capacity zero excludes every
specified physical endpoint point with null mass. Disjoint
embedded canonical rectangles imply at most one leaf through
a specified interior point. No Fatou theorem, boundary LC,
assumed finite cusp accesses or symbolic genericity.
-/
module
public import GeneralMultibrot.CanonicalActualLeafALEndpoints
public import GeneralMultibrot.CanonicalActualPointEndpointNull
public import GeneralMultibrot.CanonicalActualUnitFlow

@[expose] public section
open Set Filter Topology Metric Function Complex MeasureTheory Bornology unitInterval
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.FoliatedRectangleFlow
set_option maxHeartbeats 3000000

variable {ι:Type*} {Y:Set ℂ} {N:ι→Filter ℂ} {P:ι→ℂ→ℂ} {h:ι→ℝ}
variable {H:Sys Y N P h} {m:ℕ} {a:Fin m→Arc P h}

def MeasuredCanonicalFamily.actualInteriorPointLeaves (D:MeasuredCanonicalFamily H a) (p:ℂ) :
    Set (Fin m × ℝ):=
  {ell|ell∈Lv D.X∧∃t∈Ioo (0:ℝ) 1,D.q ell.1 ((ell.2:ℂ)+t*Complex.I)=p}

def MeasuredCanonicalFamily.actualEndpointPointLeaves (D:MeasuredCanonicalFamily H a) (p:ℂ) :
    Set (Fin m × ℝ):=
  {ell|ell∈Lv D.X∧∃u w:ℂ,∃γ:Path u w,(u=p∨w=p)∧
    ∀t∈Ioo (0:I) 1,γ t=D.q ell.1 ((ell.2:ℂ)+(t:ℝ)*Complex.I)}

/-- At most one actual physical embedded canonical leaf through
a given physical positive-time point. Its transverse mass is
zero by the exact non-atomic lm measure. -/
theorem MeasuredCanonicalFamily.actual_interior_point_null
    (D:MeasuredCanonicalFamily H a) (p:ℂ) :
    lm D.X (D.actualInteriorPointLeaves p)=0 := by
  classical
  have hS:(D.actualInteriorPointLeaves p).Subsingleton:=by
    intro ell hell ell' hell'
    obtain ⟨hL,t,ht,hP⟩:=hell
    obtain ⟨hL',t',ht',hP'⟩:=hell'
    have hb:(ell.2:ℂ)+t*Complex.I∈Bx (D.X ell.1):=by
      change ((ell.2:ℂ)+t*Complex.I).re∈Ioo 0 (D.X ell.1)∧((ell.2:ℂ)+t*Complex.I).im∈Ioo (0:ℝ) 1
      have hx:ell.2∈Ioo 0 (D.X ell.1):=hL
      simpa using And.intro hx ht
    have hb':(ell'.2:ℂ)+t'*Complex.I∈Bx (D.X ell'.1):=by
      change ((ell'.2:ℂ)+t'*Complex.I).re∈Ioo 0 (D.X ell'.1)∧((ell'.2:ℂ)+t'*Complex.I).im∈Ioo (0:ℝ) 1
      have hx:ell'.2∈Ioo 0 (D.X ell'.1):=hL'
      simpa using And.intro hx ht'
    have he:ell.1=ell'.1:=by
      by_contra hn
      exact disjoint_left.mp (D.rect.disj _ _ hn) ⟨_,hb,hP⟩ ⟨_,hb',hP'⟩
    have hb'' : (ell'.2:ℂ)+t'*Complex.I∈Bx (D.X ell.1):=he.symm ▸ hb'
    have hP'' : D.q ell.1 ((ell'.2:ℂ)+t'*Complex.I)=p:=he.symm ▸ hP'
    have hEq:=D.rect.inj ell.1 hb hb'' (hP.trans hP''.symm)
    exact Prod.ext he (by simpa using congrArg Complex.re hEq)
  by_cases hE:(D.actualInteriorPointLeaves p).Nonempty
  · obtain ⟨ell,hell⟩:=hE
    exact measure_mono_null (fun t ht=>mem_singleton_iff.mpr (hS ht hell)) (lm_noatom ell)
  · rw [Set.not_nonempty_iff_eq_empty.mp hE,measure_empty]

/-- Every specified physical omitted endpoint has zero actual
measured leaf mass, by the true point-capacity band argument. -/
theorem MeasuredCanonicalFamily.actual_endpoint_point_null
    (D:MeasuredCanonicalFamily H a) {p:ℂ} (hp:p∉Y) :
    lm D.X (D.actualEndpointPointLeaves p)=0 := by
  obtain ⟨F,hPos,hSpeed⟩:=D.actual_unit_physical_flow
  apply actual_point_endpoint_mass_zero F _ p
  intro ell hell
  obtain ⟨hL,u,w,γ,hEnd,hγ⟩:=hell
  refine ⟨D.X ell.1,ell.2,D.q ell.1,D.rect.hol _,hL,u,w,γ,hEnd,hγ,hPos ell hL,
    fun t ht=>(hSpeed ell hL t ht).ge,?_⟩
  have ht:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  refine ⟨1/2,ht,fun he=>hp ?_⟩
  rw [←he,hPos ell hL _ ht]
  apply D.rect.maps _
  change ((ell.2:ℂ)+(1/2:ℝ)*Complex.I).re∈Ioo 0 (D.X ell.1)∧((ell.2:ℂ)+(1/2:ℝ)*Complex.I).im∈Ioo (0:ℝ) 1
  have hx:ell.2∈Ioo 0 (D.X ell.1):=hL
  simpa using And.intro hx ht

/-- On a true bounded compact-ended canonical family, almost every
actual leaf is a completed physical path between its prescribed
compact ends and avoids every point in a specified finite cusp
set, including BOTH endpoints. All exceptions are null for the
same actual transverse measure. -/
theorem MeasuredCanonicalFamily.actual_ae_completed_cusp_free_leaf
    {K:ι→Set ℂ} {H':Sys Y (fun i=>𝓝ˢ (K i)) P h} (D:MeasuredCanonicalFamily H' a)
    (hY:IsBounded Y) (hK:∀i,IsCompact (K i)) (hKY:∀i,Disjoint (K i) Y)
    {Cusp:Set ℂ} (hCusp:Cusp.Finite) :
    ∀ᵐ ell ∂lm D.X,ell∈Lv D.X∧
      ∃ p∈K (a ell.1).e,∃ q∈K (a ell.1).f,∃ γ:Path p q,
        (∀ t∈Ioo (0:I) 1,γ t=D.q ell.1 ((ell.2:ℂ)+(t:ℝ)*Complex.I))∧
        ∀ t:I,γ t∉Cusp := by
  classical
  let B₀:Set (Fin m × ℝ):=⋃p:Cusp,D.actualInteriorPointLeaves p
  let B₁:Set (Fin m × ℝ):=⋃p:(Cusp\Y : Set ℂ),D.actualEndpointPointLeaves p
  letI : Finite Cusp:=hCusp
  letI : Finite (Cusp\Y : Set ℂ):=hCusp.subset diff_subset
  have hB₀:lm D.X B₀=0:=measure_iUnion_null fun p=>D.actual_interior_point_null p
  have hB₁:lm D.X B₁=0:=measure_iUnion_null fun p=>D.actual_endpoint_point_null p.2.2
  have hE₀:∀ᵐ ell ∂lm D.X,ell∉B₀:=by rw [ae_iff];simpa using hB₀
  have hE₁:∀ᵐ ell ∂lm D.X,ell∉B₁:=by rw [ae_iff];simpa using hB₁
  filter_upwards [D.actual_ae_completed_leaf hY hK,hE₀,hE₁] with ell hell hNot₀ hNot₁
  obtain ⟨hL,p,hp,q,hq,γ,hγ⟩:=hell
  refine ⟨hL,p,hp,q,hq,γ,hγ,fun t ht=>?_⟩
  by_cases ht0:t=0
  · subst t
    have hpC:p∈Cusp:=γ.source ▸ ht
    let u:(Cusp\Y:Set ℂ):=⟨p,hpC,fun hh=>disjoint_left.mp (hKY _) hp hh⟩
    exact hNot₁ (mem_iUnion.mpr ⟨u,hL,p,q,γ,Or.inl rfl,hγ⟩)
  by_cases ht1:t=1
  · subst t
    have hqC:q∈Cusp:=γ.target ▸ ht
    let u:(Cusp\Y:Set ℂ):=⟨q,hqC,fun hh=>disjoint_left.mp (hKY _) hq hh⟩
    exact hNot₁ (mem_iUnion.mpr ⟨u,hL,p,q,γ,Or.inr rfl,hγ⟩)
  have htI:t∈Ioo (0:I) 1:=⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),lt_of_le_of_ne t.2.2 ht1⟩
  let u:Cusp:=⟨γ t,ht⟩
  exact hNot₀ (mem_iUnion.mpr ⟨u,hL,(t:ℝ),htI,(hγ t htI).symm⟩)

end GeneralMultibrot.CanonicalIdeal

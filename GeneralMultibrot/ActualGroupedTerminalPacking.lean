/- Actual grouped-support width packing with distinct true columns,
physical roof labels, and full-height grouping. This is the literal
union-family version of KL's big/little rectangle counting; no
unnecessary disjointness is asserted across different full heights. -/
module
public import GeneralMultibrot.ActualSupportedWidthPacking

@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal BigOperators Classical
open GeneralMultibrot.ParametricWidth GeneralMultibrot.ActualMeasuredVerticalWidth
open GeneralMultibrot.ActualSupportedWidthPacking
namespace GeneralMultibrot.ActualGroupedTerminalPacking
set_option maxHeartbeats 10000000

/-- Union of literal selected families/supports over a finite fiber. -/
def fiberUnion {α β X:Type} (v:α→β) (S:α→ Set X) (b:β):Set X:=
  ⋃x:{x:α//v x=b},S x

theorem mem_fiberUnion {α β X:Type} {v:α→β} {S:α→ Set X} {b:β} {z:X}:
    z∈fiberUnion v S b↔∃x,v x=b∧z∈S x:=by
  constructor
  · intro hz;obtain ⟨x,hx⟩:=mem_iUnion.1 hz;exact ⟨x,x.2,hx⟩
  · rintro ⟨x,hx,hz⟩;exact mem_iUnion.2 ⟨⟨x,hx⟩,hz⟩

theorem fiberUnion_measurable {α β:Type} [Fintype α] (v:α→β) (S:α→ Set ℂ)
    (hSm:∀x,MeasurableSet (S x)) (b:β):MeasurableSet (fiberUnion v S b):=by
  classical
  exact MeasurableSet.iUnion (fun x:{x:α//v x=b}=>hSm x)

theorem fiberUnion_supported {α β:Type} (v:α→β) (Γ:α→ Set (Curve Ipar ℂ)) (S:α→ Set ℂ)
    (hS:∀x,∀γ∈Γ x,∀t,γ.path t∈S x) (b:β):
    ∀γ∈fiberUnion v Γ b,∀t,γ.path t∈fiberUnion v S b:=by
  intro γ hγ t
  obtain ⟨x,hx,hγ'⟩:=mem_fiberUnion.1 hγ
  exact mem_fiberUnion.2 ⟨x,hx,hS x γ hγ' t⟩

theorem fiberUnion_disjoint {α β X:Type} (v:α→β) (S:α→ Set X) {b c:β}
    (h:∀x y,v x=b→ v y=c→ Disjoint (S x) (S y)):
    Disjoint (fiberUnion v S b) (fiberUnion v S c):=by
  refine disjoint_left.2 fun z hz hw=>?_
  obtain ⟨x,hx,hz'⟩:=mem_fiberUnion.1 hz
  obtain ⟨y,hy,hw'⟩:=mem_fiberUnion.1 hw
  exact disjoint_left.1 (h x y hx hy) hz' hw'

/-- Parallel packing over actual disjoint support fibers. -/
theorem actual_fiber_width_sum_le {α β:Type} [Fintype α]
    (v:α→β) (Γ:α→ Set (Curve Ipar ℂ)) (S:α→ Set ℂ)
    (hSm:∀x,MeasurableSet (S x))
    (hS:∀x,∀γ∈Γ x,∀t,γ.path t∈S x) (b:β)
    (hPair:∀x y,x≠y→ v x=b→ v y=b→ Disjoint (S x) (S y)):
    (∑x:{x:α//v x=b},width volume (Γ x))≤width volume (fiberUnion v Γ b):=by
  classical
  exact actual_disjoint_supported_parallel (fun x:{x:α//v x=b}=>Γ x) (fun x=>S x)
    (fun x=>hSm x) (fun x y hne=>hPair x y (fun h=>hne (Subtype.ext h)) x.2 y.2)
    (fun x=>hS x)

theorem actual_fiber_overflows {α β:Type} (v:α→β) (Γ:α→ Set (Curve Ipar ℂ)) (b:β)
    (Δ:Set (Curve Ipar ℂ))
    (hOver:∀x,v x=b→∀γ∈Γ x,∀ρ:ℂ→ℝ≥0∞,Measurable ρ→∃δ∈Δ,length δ ρ≤length γ ρ):
    width volume (fiberUnion v Γ b)≤width volume Δ:=by
  apply actual_width_mono_overflow
  intro γ hγ ρ hρ
  obtain ⟨x,hx,hγ'⟩:=mem_fiberUnion.1 hγ
  exact hOver x hx γ hγ' ρ hρ

/-- For actual terminal data, b_i is the sum over actual roof labels
of the widths of the unions of all families with that (column,roof).
Distinct columns with matched roof have disjoint true supports.
First-column groups with different roofs also have disjoint supports.
This yields the two global geometric column-width bounds. -/
theorem actual_grouped_terminal_collar_bounds {T Roof:Type} [Fintype T] [Fintype Roof] {m:ℕ} (hm:0<m)
    (col:T→ Fin m) (roof:T→ Roof) (Γ:T→ Set (Curve Ipar ℂ)) (S:T→ Set ℂ)
    (hSm:∀x,MeasurableSet (S x)) (hS:∀x,∀γ∈Γ x,∀t,γ.path t∈S x)
    (hDiffCol:∀x y,roof x=roof y→ col x≠col y→ Disjoint (S x) (S y))
    (hDiffRoof:∀x y,(col x).val=0→(col y).val=0→ roof x≠roof y→ Disjoint (S x) (S y))
    (Outer:Set (Curve Ipar ℂ)) (Collar:Roof→ Set (Curve Ipar ℂ))
    (hOuter:∀x,(col x).val=0→∀γ∈Γ x,∀ρ:ℂ→ℝ≥0∞,Measurable ρ→∃δ∈Outer,length δ ρ≤length γ ρ)
    (hCollar:∀x,∀γ∈Γ x,∀ρ:ℂ→ℝ≥0∞,Measurable ρ→∃δ∈Collar (roof x),length δ ρ≤length γ ρ):
    let v:=fun x=>(col x,roof x)
    let b(i:Fin m):ℝ≥0∞:=∑j:Roof,width volume (fiberUnion v Γ (i,j))
    b ⟨0,hm⟩≤width volume Outer∧(∑i:Fin m,b i)≤∑j:Roof,width volume (Collar j):=by
  classical
  let v:=fun x=>(col x,roof x)
  let G(i:Fin m)(j:Roof):Set (Curve Ipar ℂ):=fiberUnion v Γ (i,j)
  let H(i:Fin m)(j:Roof):Set ℂ:=fiberUnion v S (i,j)
  let i₀:Fin m:=⟨0,hm⟩
  have hM(i:Fin m)(j:Roof):MeasurableSet (H i j):=fiberUnion_measurable v S hSm (i,j)
  have hHS(i:Fin m)(j:Roof):∀γ∈G i j,∀t,γ.path t∈H i j:=fiberUnion_supported v Γ S hS (i,j)
  have hD(i:Fin m)(i':Fin m)(j:Roof)(hne:i≠i'):Disjoint (H i j) (H i' j):=
    fiberUnion_disjoint v S fun x y hx hy=>hDiffCol x y
      ((congrArg Prod.snd hx).trans (congrArg Prod.snd hy).symm)
      (fun he=>hne ((congrArg Prod.fst hx).symm.trans (he.trans (congrArg Prod.fst hy))))
  have hD'(j j':Roof)(hne:j≠j'):Disjoint (H i₀ j) (H i₀ j'):=
    fiberUnion_disjoint v S fun x y hx hy=>hDiffRoof x y
      (congrArg Fin.val (congrArg Prod.fst hx))
      (congrArg Fin.val (congrArg Prod.fst hy))
      (fun he=>hne ((congrArg Prod.snd hx).symm.trans (he.trans (congrArg Prod.snd hy))))
  have hOuterUnion:width volume (⋃j:Roof,G i₀ j)≤width volume Outer:=by
    apply actual_width_mono_overflow
    intro γ hγ ρ hρ
    obtain ⟨j,hj⟩:=mem_iUnion.1 hγ
    obtain ⟨x,hx,hγ'⟩:=mem_fiberUnion.1 hj
    exact hOuter x (congrArg Fin.val (congrArg Prod.fst hx)) γ hγ' ρ hρ
  have hCollarUnion(j:Roof):width volume (⋃i:Fin m,G i j)≤width volume (Collar j):=by
    apply actual_width_mono_overflow
    intro γ hγ ρ hρ
    obtain ⟨i,hi⟩:=mem_iUnion.1 hγ
    obtain ⟨x,hx,hγ'⟩:=mem_fiberUnion.1 hi
    have hR:roof x=j:=congrArg Prod.snd hx
    simpa only [hR] using hCollar x γ hγ' ρ hρ
  have hFirst:∑j:Roof,width volume (G i₀ j)≤width volume Outer:=
    (actual_disjoint_supported_parallel (G i₀) (H i₀) (hM i₀) (fun j j' hne=>hD' j j' hne) (hHS i₀)).trans hOuterUnion
  have hTotal(j:Roof):∑i:Fin m,width volume (G i j)≤width volume (Collar j):=
    (actual_disjoint_supported_parallel (fun i=>G i j) (fun i=>H i j) (fun i=>hM i j)
      (fun i i' hne=>hD i i' j hne) (fun i=>hHS i j)).trans (hCollarUnion j)
  refine ⟨hFirst,?_⟩
  change (∑i:Fin m,∑j:Roof,width volume (G i j))≤∑j:Roof,width volume (Collar j)
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _=>hTotal j

/-- At a fixed full height and column, genuine pairwise support
separation for each matching roof allows the sum of all those row
terminal widths to fit the actual union-width b_i, even though other
full heights in the b_i unions need not be disjoint. -/
theorem actual_grouped_terminal_height_column {T Roof H:Type} [Fintype T] [Fintype Roof] {m:ℕ}
    (col:T→ Fin m) (roof:T→ Roof) (height:T→ H)
    (Γ:T→ Set (Curve Ipar ℂ)) (S:T→ Set ℂ)
    (hSm:∀x,MeasurableSet (S x)) (hS:∀x,∀γ∈Γ x,∀t,γ.path t∈S x)
    (hPair:∀x y,x≠y→ col x=col y→ roof x=roof y→ height x=height y→ Disjoint (S x) (S y))
    (i:Fin m) (h:H):
    (∑x:{x:T//col x=i∧height x=h},width volume (Γ x))≤
      ∑j:Roof,width volume (fiberUnion (fun x=>(col x,roof x)) Γ (i,j)):=by
  classical
  let X:Type:={x:T//col x=i∧height x=h}
  let v:X→ Roof:=fun x=>roof x
  let L:X→ Set (Curve Ipar ℂ):=fun x=>Γ x
  let A:X→ Set ℂ:=fun x=>S x
  rw [←Fintype.sum_fiberwise v (fun x:X=>width volume (L x))]
  apply Finset.sum_le_sum
  intro j hj
  have hFib:∑x:{x:X//v x=j},width volume (L x)≤width volume (fiberUnion v L j):=
    actual_fiber_width_sum_le v L A (fun x=>hSm x) (fun x=>hS x) j
      (fun x y hne hx hy=>hPair x y (fun he=>hne (Subtype.ext he))
        (x.2.1.trans y.2.1.symm) (hx.trans hy.symm) (x.2.2.trans y.2.2.symm))
  refine hFib.trans (actual_width_mono_overflow _ _ ?_)
  intro γ hγ ρ hρ
  obtain ⟨x,hx,hγ'⟩:=mem_fiberUnion.1 hγ
  exact ⟨γ,mem_fiberUnion.2 ⟨x,Prod.ext x.2.1 hx,hγ'⟩,le_rfl⟩

end GeneralMultibrot.ActualGroupedTerminalPacking

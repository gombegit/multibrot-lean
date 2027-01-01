/- Complete actual selected-terminal width calculus: variable-height
rows of true retained measured harmonic leaves, true open terminal
supports for every row/column, and true physical overflow into the
specific collar families. Geometric support disjointness assumptions
are precisely those proved by the separate actual buffered overlap
theorems. This integrates the measured parallel/series packing with
the KL harmonic-sum arithmetic. -/
module
public import GeneralMultibrot.ActualGroupedTerminalPacking
public import GeneralMultibrot.ActualRouteWidthGrouping

@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ENNReal Classical
open GeneralMultibrot.ParametricWidth GeneralMultibrot.ActualMeasuredVerticalWidth
open GeneralMultibrot.ActualSupportedWidthPacking GeneralMultibrot.ActualGroupedTerminalPacking
open GeneralMultibrot.ActualRouteWidthGrouping GeneralMultibrot.QuasiAdditivityArithmetic
namespace GeneralMultibrot.ActualSelectedTerminalsQA
set_option maxHeartbeats 12000000

/-- Arithmetic and metric proof of KL given the literal physical
retained row families and actual selected terminal supports, with all
geometry expressed as path support/overflow and true disjointness. -/
theorem actual_selected_terminals_QA {Rows Roof:Type} [Fintype Rows] [Fintype Roof]
    (m:ℕ) (hm:0<m) (k:Rows→ℕ) (hk:∀r,1≤k r∧k r≤m) (hMax:∃r,k r=m)
    (G:Rows→ Set (Curve Ipar ℂ))
    (Γ:(Σ r:Rows,Fin (k r))→ Set (Curve Ipar ℂ))
    (S:(Σ r:Rows,Fin (k r))→ Set ℂ)
    (roof:(Σ r:Rows,Fin (k r))→ Roof)
    (hCore:∀r,0<(width volume (G r)).toReal)
    (hSm:∀x,MeasurableSet (S x)) (hS:∀x,∀γ∈Γ x,∀t,γ.path t∈S x)
    (hOver:∀x,∀g∈G x.1,∀ρ:ℂ→ℝ≥0∞,Measurable ρ→∃δ∈Γ x,length δ ρ≤length g ρ)
    (hRow:∀r,Pairwise (fun i j:Fin (k r)=>Disjoint (S ⟨r,i⟩) (S ⟨r,j⟩)))
    (hDiffCol:∀x y,roof x=roof y→ x.2.val≠y.2.val→ Disjoint (S x) (S y))
    (hDiffRoof:∀x y,x.2.val=0→ y.2.val=0→ roof x≠roof y→ Disjoint (S x) (S y))
    (hSameHeight:∀x y,x≠y→ x.2.val=y.2.val→ roof x=roof y→ k x.1=k y.1→ Disjoint (S x) (S y))
    (Outer:Set (Curve Ipar ℂ)) (Collar:Roof→ Set (Curve Ipar ℂ))
    (hOuter:∀x,x.2.val=0→∀γ∈Γ x,∀ρ:ℂ→ℝ≥0∞,Measurable ρ→∃δ∈Outer,length δ ρ≤length γ ρ)
    (hCollar:∀x,∀γ∈Γ x,∀ρ:ℂ→ℝ≥0∞,Measurable ρ→∃δ∈Collar (roof x),length δ ρ≤length γ ρ)
    (hOuterFin:width volume Outer≠∞) (hCollarFin:∀j,width volume (Collar j)≠∞)
    {Y:ℝ} (hY:0≤Y) (hRet:(5/6:ℝ)*Y≤∑r:Rows,(width volume (G r)).toReal):
    Y^2≤2*(width volume Outer).toReal*∑j:Roof,(width volume (Collar j)).toReal:=by
  classical
  let T:=Σ r:Rows,Fin (k r)
  let col(x:T):Fin m:=⟨x.2.val,x.2.isLt.trans_le (hk x.1).2⟩
  let v(x:T):Fin m×Roof:=(col x,roof x)
  let U(i:Fin m)(j:Roof):Set (Curve Ipar ℂ):=fiberUnion v Γ (i,j)
  let w(i:Fin m):ℝ≥0∞:=∑j:Roof,width volume (U i j)
  let b(i:ℕ):ℝ:=if hi:i<m then (w ⟨i,hi⟩).toReal else 1
  let p(r:Rows):ℝ:=(width volume (G r)).toReal
  let q(r:Rows)(i:ℕ):ℝ:=if hi:i<k r then (width volume (Γ ⟨r,⟨i,hi⟩⟩)).toReal else 1
  have hUF(i:Fin m)(j:Roof):width volume (U i j)≤width volume (Collar j):=by
    apply actual_fiber_overflows
    intro x hx γ hγ ρ hρ
    have hR:roof x=j:=congrArg Prod.snd hx
    simpa [hR] using hCollar x γ hγ ρ hρ
  have hUFin(i:Fin m)(j:Roof):width volume (U i j)≠∞:=ne_top_of_le_ne_top (hCollarFin j) (hUF i j)
  have hwFin(i:Fin m):w i≠∞:=ENNReal.sum_ne_top.2 (fun j _=>hUFin i j)
  have hΓGroup(x:T):width volume (Γ x)≤width volume (U (col x) (roof x)):=by
    apply actual_width_mono_overflow
    intro γ hγ ρ hρ
    exact ⟨γ,mem_fiberUnion.2 ⟨x,rfl,hγ⟩,le_rfl⟩
  have hΓFin(x:T):width volume (Γ x)≠∞:=ne_top_of_le_ne_top (hUFin _ _) (hΓGroup x)
  have hpΓ(x:T):width volume (G x.1)≤width volume (Γ x):=
    actual_width_mono_overflow _ _ (hOver x)
  have hΓPos(x:T):0<(width volume (Γ x)).toReal:=(hCore x.1).trans_le (ENNReal.toReal_mono (hΓFin x) (hpΓ x))
  have hPositiveB(i:ℕ)(hi:i<m):0<b i:=by
    obtain ⟨r,hr⟩:=hMax
    let x:T:=⟨r,⟨i,by omega⟩⟩
    have hC:col x=⟨i,hi⟩:=rfl
    have hW:width volume (Γ x)≤w (col x):=(hΓGroup x).trans
      (Finset.single_le_sum (fun j _=>show 0≤width volume (U (col x) j) from bot_le) (Finset.mem_univ (roof x)))
    have hPos:0<(w (col x)).toReal:=(hΓPos x).trans_le (ENNReal.toReal_mono (hwFin _) hW)
    simpa [b,hi,hC] using hPos
  have hSeries(r:Rows):p r≤harmonicWidth (q r) (k r-1):=by
    haveI:Nonempty (Fin (k r)):=⟨⟨0,(hk r).1⟩⟩
    have H:=actual_disjoint_supported_series_harmonic (G r) (fun i:Fin (k r)=>Γ ⟨r,i⟩)
      (fun i=>S ⟨r,i⟩) (fun i=>hSm ⟨r,i⟩) (hRow r) (fun i=>hS ⟨r,i⟩)
      (fun i=>hOver ⟨r,i⟩) (fun i=>hΓFin ⟨r,i⟩) (fun i=>hΓPos ⟨r,i⟩)
    rw [harmonicWidth,Nat.sub_add_cancel (hk r).1,←Fin.sum_univ_eq_sum_range]
    simpa [p,q] using H
  obtain ⟨hFirst0,hTotal0⟩:=actual_grouped_terminal_collar_bounds hm col roof Γ S hSm hS
    (fun x y he hn=>hDiffCol x y he (fun e=>hn (Fin.ext e))) 
    (fun x y hx hy he=>hDiffRoof x y hx hy he)
    Outer Collar hOuter hCollar
  have hFirst:b 0≤(width volume Outer).toReal:=by
    rw [show b 0=(w ⟨0,hm⟩).toReal from dif_pos hm]
    exact ENNReal.toReal_mono hOuterFin hFirst0
  have hTotal:∑i∈Finset.range m,b i≤∑j:Roof,(width volume (Collar j)).toReal:=by
    have hFin:(∑j:Roof,width volume (Collar j))≠∞:=ENNReal.sum_ne_top.2 (fun j _=>hCollarFin j)
    have H:=ENNReal.toReal_mono hFin hTotal0
    change (∑i:Fin m,w i).toReal≤_ at H
    rw [ENNReal.toReal_sum (fun i _=>hwFin i),ENNReal.toReal_sum (fun j _=>hCollarFin j)] at H
    rw [←Fin.sum_univ_eq_sum_range]
    simpa [b] using H
  have hCol(a:ℕ)(ha:a<m)(i:ℕ)(hi:i≤a):
      ∑r∈(Finset.univ.filter fun r:Rows=>k r=a+1),q r i≤b i:=by
    have him:i<m:=hi.trans_lt ha
    have H:=actual_grouped_terminal_height_column col roof (fun x:T=>k x.1) Γ S hSm hS
      (fun x y hne hc hr hh=>hSameHeight x y hne (congrArg Fin.val hc) hr hh) ⟨i,him⟩ (a+1)
    let X:= {r:Rows//k r=a+1}
    let Z:={x:T//col x=⟨i,him⟩∧k x.1=a+1}
    let e:X≃Z:=
      { toFun:=fun r=>⟨⟨r,⟨i,by have hr:=r.2;omega⟩⟩,rfl,r.2⟩
        invFun:=fun x=>⟨x.1.1,x.2.2⟩
        left_inv:=fun r=>rfl
        right_inv:=fun x=>Subtype.ext (by
          rcases x with ⟨⟨r,j⟩,hx⟩
          have hEq:j.val=i:=congrArg Fin.val hx.1
          apply Sigma.ext
          · rfl
          · exact heq_of_eq (Fin.ext hEq.symm)) }
    have hW:∑r:X,width volume (Γ (e r).1)≤w ⟨i,him⟩:=by
      apply (e.sum_comp (fun z:Z=>width volume (Γ z.1))).le.trans
      change (∑z:Z,width volume (Γ z.1))≤∑j:Roof,width volume (fiberUnion v Γ (⟨i,him⟩,j))
      convert H using 1 <;> congr 1 <;> first | exact Subsingleton.elim _ _ | ext z; simp
    have hR:=ENNReal.toReal_mono (hwFin _) hW
    rw [ENNReal.toReal_sum (fun r _=>hΓFin (e r).1)] at hR
    have hEq(r:X):q r i=(width volume (Γ (e r).1)).toReal:=by
      have hr:i<k r:=by have he:=r.2;omega
      rw [show q r i=(width volume (Γ ⟨r,⟨i,hr⟩⟩)).toReal from dif_pos hr]
      rfl
    simp_rw [←hEq] at hR
    let F:=Finset.univ.filter (fun r:Rows=>k r=a+1)
    let e':X≃↥F:=
      { toFun:=fun r=>⟨r,Finset.mem_filter.2 ⟨Finset.mem_univ _,r.2⟩⟩
        invFun:=fun r=>⟨r,(Finset.mem_filter.1 r.2).2⟩
        left_inv:=fun r=>rfl
        right_inv:=fun r=>rfl }
    have he':(∑r:X,q r i)=∑r∈F,q r i:=calc
      _=∑r:↥F,q r i:=Fintype.sum_equiv e' _ _ (fun _=>rfl)
      _=_:=by
        convert (Finset.sum_coe_sort F (fun r:Rows=>q r i)) using 1 <;> congr 1 <;> first | exact Subsingleton.elim _ _ | ext z; simp
    rw [he'] at hR
    rw [show b i=(w ⟨i,him⟩).toReal from dif_pos him]
    exact hR
  exact qa_of_variable_height_actual_rows m hm k hk p q b (fun r=>ENNReal.toReal_nonneg)
    (fun r i hi=>by simpa [q,hi] using hΓPos (⟨r,⟨i,hi⟩⟩:T)) hPositiveB hSeries hCol
    ENNReal.toReal_nonneg hY hRet hFirst hTotal

end GeneralMultibrot.ActualSelectedTerminalsQA

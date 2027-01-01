/-
Private general-degree Multibrot, DL-waves §1 Lemma 2.
Exact dyadic logarithmic loss for genuine smooth physical arcs. Only
the local covering period enters the span hypothesis. The matching
near family consists of actual strip paths with endpoints in the
two sides of the true quadrilateral; this theorem does not infer
a span from an unproved projection injectivity assumption.
-/
module
public import GeneralMultibrot.ActualDLFarArcs
public import GeneralMultibrot.ActualWidthSubadditivity

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDLFarArcs
noncomputable section
namespace GeneralMultibrot.ActualDLFarDyadic
set_option maxHeartbeats 1900000

/-- A physical projected curve with genuine lower-line endpoint
labels, in the same strip lift. No boundary point identification or
global injectivity of the analytic projection is required. -/
def HasEnds {h:ℝ}{P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P (S h))
    (γ:Curve Ipar ℂ)(x y:ℝ):Prop :=
    ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar (S h)),
      γ=smoothCurve (P∘g) (Pd.continuousOn.comp gd.continuousOn gm)∧
      Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))∧
      Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ))

def nearFamily {h:ℝ}{P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P (S h))(u v:ℝ):Set (Curve Ipar ℂ):=
  {γ|∃x∈Icc (v-1) u,∃y∈Icc v (u+1),HasEnds Pd γ x y}

def farFamily {h:ℝ}{P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P (S h))(u v:ℝ)(m:ℕ):Set (Curve Ipar ℂ):=
  {γ|∃x y:ℝ,x≤u∧v≤y∧y-x≤2^m∧(x<v-1∨u+1<y)∧HasEnds Pd γ x y}

def overFamily {h:ℝ}{P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P (S h))(u v:ℝ)(m:ℕ):Set (Curve Ipar ℂ):=
  {γ|∃x y:ℝ,x≤u∧v≤y∧y-x≤2^m∧HasEnds Pd γ x y}

/-- Exact enumeration of the dyadic annular scales. -/
lemma dyadic_band (k:ℕ){r:ℝ}(h₁:1<r)(h₂:r≤2^k):
    ∃i<k,2^i≤r∧r≤2^(i+1):=by
  induction k with
  | zero => simp at h₂;linarith
  | succ k ih =>
    rcases le_total r (2^k) with h|h
    · obtain ⟨i,hi,hb⟩:=ih h
      exact ⟨i,by omega,hb⟩
    · exact ⟨k,by omega,h,h₂⟩

/-- True physical far-arc width ≤ 6m. The projection is permitted
infinitely many sheets; only the span bound 2^m on each chosen lift
is used. Reversal handles the right dyadic bands. -/
theorem actual_far_dyadic_width {h:ℝ}{P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P (S h))
    (Pn:∀z∈S h,deriv P z≠0){u v:ℝ}(huv:u<v)(m:ℕ):
    width volume (farFamily Pd u v m)≤6*(m:ℝ≥0∞):=by
  let L:Fin m→Set (Curve Ipar ℂ):=fun i=>{γ|∃x∈Icc (v-2^(i.val+1)) (v-2^i.val),∃y:ℝ,v≤y∧HasEnds Pd γ x y}
  let R:Fin m→Set (Curve Ipar ℂ):=fun i=>{γ|∃y∈Icc (u+2^i.val) (u+2^(i.val+1)),∃x:ℝ,x≤u∧HasEnds Pd γ x y}
  have hL(i:Fin m):width volume (L i)≤3:=by
    have hp:(0:ℝ)<2^i.val:=by positivity
    have he:(2:ℝ)^(i.val+1)=2*2^i.val:=pow_succ' _ _
    refine actual_physical_far_arc_width (x₀:=v-2^(i.val+1)) hp Pd Pn (L i) ?_
    intro γ hγ
    obtain ⟨x,hx,y,hy,g,gd,gm,hγ',h0,h1⟩:=hγ
    refine ⟨g,gd,gm,hγ',x,y,⟨hx.1,?_⟩,?_,Or.inl ⟨h0,h1⟩⟩
    · rw [he];linarith [hx.2]
    · exact (show (2:ℝ)^i.val≤y-x by linarith [hx.2]).trans (le_abs_self _)
  have hR(i:Fin m):width volume (R i)≤3:=by
    have hp:(0:ℝ)<2^i.val:=by positivity
    have he:(2:ℝ)^(i.val+1)=2*2^i.val:=pow_succ' _ _
    refine actual_physical_far_arc_width (x₀:=u+2^i.val) hp Pd Pn (R i) ?_
    intro γ hγ
    obtain ⟨y,hy,x,hx,g,gd,gm,hγ',h0,h1⟩:=hγ
    refine ⟨g,gd,gm,hγ',y,x,⟨hy.1,?_⟩,?_,Or.inr ⟨h0,h1⟩⟩
    · rw [he] at hy;linarith [hy.2]
    · rw [abs_sub_comm];exact (show (2:ℝ)^i.val≤y-x by linarith [hy.1]).trans (le_abs_self _)
  let F:Bool×Fin m→Set (Curve Ipar ℂ):=fun i=>if i.1 then L i.2 else R i.2
  have hF(i:Bool×Fin m):width volume (F i)≤3:=by
    rcases i with ⟨b,i⟩;cases b
    · simpa [F] using hR i
    · simpa [F] using hL i
  refine (actual_width_mono (Γ:=farFamily Pd u v m) (Δ:=⋃i,F i) ?_).trans ?_
  · intro γ hγ
    obtain ⟨x,y,hx,hy,hspan,hFar,hEnds⟩:=hγ
    rcases hFar with hl|hr
    · obtain ⟨i,hi,h1,h2⟩:=dyadic_band m (r:=v-x) (by linarith) (by linarith)
      exact mem_iUnion.mpr ⟨(true,⟨i,hi⟩),by
        simp only [F,if_true]
        exact ⟨x,⟨by linarith,by linarith⟩,y,hy,hEnds⟩⟩
    · obtain ⟨i,hi,h1,h2⟩:=dyadic_band m (r:=y-u) (by linarith) (by linarith)
      exact mem_iUnion.mpr ⟨(false,⟨i,hi⟩),by
        simp only [F,Bool.false_eq_true,if_false]
        exact ⟨y,⟨by linarith,by linarith⟩,x,hx,hEnds⟩⟩
  refine (actual_width_finite_iUnion_le volume F).trans ?_
  calc
    _≤∑_i:Bool×Fin m,(3:ℝ≥0∞):=Finset.sum_le_sum fun i _=>hF i
    _=6*(m:ℝ≥0∞):=by simp [Fintype.card_prod,Fintype.card_bool,mul_assoc,mul_comm,mul_left_comm] <;> ring

/-- The near arcs and actual logarithmic winding defect, separately.
The near term is the width of the literal marked side family. -/
theorem actual_over_dyadic_width {h:ℝ}{P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P (S h))
    (Pn:∀z∈S h,deriv P z≠0){u v:ℝ}(huv:u<v)(m:ℕ):
    width volume (overFamily Pd u v m)≤width volume (nearFamily Pd u v)+6*(m:ℝ≥0∞):=by
  let F:Bool→Set (Curve Ipar ℂ):=fun b=>if b then nearFamily Pd u v else farFamily Pd u v m
  have hsub:overFamily Pd u v m⊆⋃b,F b:=by
    intro γ hγ
    obtain ⟨x,y,hx,hy,hs,hEnds⟩:=hγ
    by_cases hl:v-1≤x
    · by_cases hr:y≤u+1
      · exact mem_iUnion.mpr ⟨true,by simp only [F,if_true];exact ⟨x,⟨hl,hx⟩,y,⟨hy,hr⟩,hEnds⟩⟩
      · exact mem_iUnion.mpr ⟨false,by simp only [F,Bool.false_eq_true,if_false];exact ⟨x,y,hx,hy,hs,Or.inr (lt_of_not_ge hr),hEnds⟩⟩
    · exact mem_iUnion.mpr ⟨false,by simp only [F,Bool.false_eq_true,if_false];exact ⟨x,y,hx,hy,hs,Or.inl (lt_of_not_ge hl),hEnds⟩⟩
  refine (actual_width_mono hsub).trans ((actual_width_finite_iUnion_le volume F).trans ?_)
  simpa [F,Fintype.sum_bool,add_comm] using
    add_le_add_left (actual_far_dyadic_width Pd Pn huv m) (width volume (nearFamily Pd u v))

end GeneralMultibrot.ActualDLFarDyadic

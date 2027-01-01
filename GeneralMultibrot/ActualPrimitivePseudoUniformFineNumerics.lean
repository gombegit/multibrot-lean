/- Independent finite positive numerical choices. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoNarrowLowSystem
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open GeneralMultibrot.ActualPrimitivePseudoNarrowLowSystem
namespace GeneralMultibrot.ActualPrimitivePseudoUniformFineSetup
set_option autoImplicit false

theorem actual_pseudo_uniform_contour_below {p:ℕ}(y t:Fin p→ℝ)(hy:∀i,0<y i)(ht:∀i,0<t i)
    (m₀:ℕ):∃m≥m₀,∀i,y i/(m+1:ℝ)<t i:=by
  classical
  let v:Fin p→ℝ:=fun i=>t i/y i
  obtain ⟨ε,hε,hV⟩:=actual_common_positive_height v (fun i=>div_pos (ht i) (hy i))
  obtain ⟨N,hN⟩:=exists_nat_one_div_lt hε
  let m:=max N m₀
  refine ⟨m,le_max_right _ _,fun i=>?_⟩
  have hPos:0<(m+1:ℝ):=by positivity
  have hNPos:0<(N+1:ℝ):=by positivity
  have hInv:(1:ℝ)/(m+1)≤1/(N+1):=one_div_le_one_div_of_le hNPos (by exact_mod_cast Nat.succ_le_succ (le_max_left N m₀))
  have hI:=((hInv.trans_lt hN).trans_le (hV i))
  have h:=mul_lt_mul_of_pos_right hI (hy i)
  dsimp [v] at h
  rw [div_mul_cancel₀ _ (hy i).ne'] at h
  simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using h

theorem actual_pseudo_uniform_eta {ι:Type}[Fintype ι](v:ι→ℝ)(hv:∀i,0<v i+1):
    ∃η:ℝ,0<η∧η+η<1∧∀i,2*(η+η)*(v i+1)≤1:=by
  classical
  obtain ⟨a,ha,hA⟩:=actual_common_positive_height
    (fun i:ι=>1/(8*(v i+1)))
    (fun i=>one_div_pos.mpr (mul_pos (by norm_num) (hv i)))
  let η:ℝ:=min a (1/8)
  have hη:0<η:=lt_min ha (by norm_num)
  have hη8:η≤1/8:=min_le_right _ _
  refine ⟨η,hη,by linarith,fun i=>?_⟩
  have h1:η≤1/(8*(v i+1)):=(min_le_left _ _).trans (hA i)
  have h2:=mul_le_mul_of_nonneg_right h1 (hv i).le
  have he:(1/(8*(v i+1)))*(v i+1)=1/8:=by field_simp [ne_of_gt (hv i)]
  rw [he] at h2
  calc
    2*(η+η)*(v i+1)=4*(η*(v i+1)):=by ring
    _ ≤ 4*(1/8):=mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ 1:=by norm_num

end GeneralMultibrot.ActualPrimitivePseudoUniformFineSetup

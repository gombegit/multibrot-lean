/- Recovery reconstruction of the literal contour parametrization
and finite lifted arch interfaces. -/
module
public import GeneralMultibrot.ActualALSewnContourLifts
public import GeneralMultibrot.CanonicalPhysicalEnds
public import GeneralMultibrot.CanonicalUniversalEnd
public import GeneralMultibrot.RouteOrderA
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualALSewnEscapeArch
set_option maxHeartbeats 2600000

theorem actual_all_target_contour_values {X D:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h r:ℝ}
    (A:AF X N P h)(hr:0<r)(hrh:r<h)
    (hFront:frontier D=(fun t:ℝ=>P ((t:ℂ)+(r:ℂ)*I)) '' Icc 0 1)(t:ℝ):
    P ((t:ℂ)+(r:ℂ)*I)∈frontier D:=by
  let n:ℤ:=⌊t⌋
  let u:ℝ:=t-(n:ℝ)
  have hu:u∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr (Int.floor_le _),(Int.fract_lt_one _).le⟩
  have hS:(u:ℂ)+(r:ℂ)*I∈S h:=by simp[S,hr,hrh]
  rw[hFront]
  refine ⟨u,hu,?_⟩
  have he:(t:ℂ)+(r:ℂ)*I=((u:ℂ)+(r:ℂ)*I)+(n:ℂ):=by dsimp[u];push_cast;ring
  rw[he,A.per hS]

/-- Actual full family of differentiable contour parameters. -/
theorem actual_target_contour_diff {X:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h r:ℝ}
    (A:AF X N P h)(hr:0<r)(hrh:r<h)(t:ℝ):
    DifferentiableAt ℝ (fun u:ℝ=>P ((u:ℂ)+(r:ℂ)*I)) t:=by
  have hS:(t:ℂ)+(r:ℂ)*I∈S h:=by simp[S,hr,hrh]
  exact ((A.diff.differentiableAt ((isOpen_S h).mem_nhds hS)).restrictScalars ℝ).comp t (by fun_prop)

/-- Literal finite arch of compact inner holes and a genuine regular
open outer trim, closed outside ambient source. The exact compact
geometry is deliberately kept explicit, to be derived from the
whole proper inverse components rather than assumed at endpoint. -/
def actual_escape_arch_of_physical_holes {ι:Type}[Finite ι]
    (A U:Set ℂ)(V:ι→Set ℂ)(hUo:IsOpen U)(hUi:interior (closure U)=U)
    (hVo:∀i,IsOpen (V i))(hIn:∀i,closure (V i)⊆U)
    (hDis:Pairwise (Disjoint on fun i=>closure (V i))):Arch ℂ (Option ι) where
  isle:=fun i=>i.elim Uᶜ (fun j=>closure (V j))
  intr:=fun i=>i.elim (closure U)ᶜ V
  W:=A
  fin:=inferInstance
  closed:=by rintro (_|i);exact hUo.isClosed_compl;exact isClosed_closure
  io:=by rintro (_|i);exact isClosed_closure.isOpen_compl;exact hVo i
  disj:=by
    rintro (_|i) (_|j) z hz hw
    · rfl
    · exact False.elim (hz (hIn j hw))
    · exact False.elim (hw (hIn i hz))
    · congr 1
      by_contra hn
      exact disjoint_left.1 (hDis hn) hz hw
  sub:=by rintro (_|i);exact compl_subset_compl.mpr subset_closure;exact subset_closure
  dense:=by
    rintro (_|i)
    · change Uᶜ⊆closure ((closure U)ᶜ)
      rw[closure_compl,hUi]
    · exact subset_rfl
end GeneralMultibrot.ActualALSewnEscapeArch

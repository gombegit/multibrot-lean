/-
The chosen true low target circles are one-turn injective after
excluding their endpoint parameter. Distinct continuous inverse
contour lifts in the actual unbranched sewn cover never meet. These
facts justify distinct physical contact heights, not just symbolic
root labels, when applying the local regular-contact atlas.
-/
module
public import GeneralMultibrot.PrimitiveActualLowSystem
public import GeneralMultibrot.ActualALSewnRegularCover
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover
namespace GeneralMultibrot.ActualALSewnRegularContourSeparation
set_option maxHeartbeats 1100000
set_option Elab.async false

/-- Actual low collar fibers are integer deck translations. Two
horizontal contour parameters strictly between zero and one therefore
cannot give equal points unless the real parameters are equal. -/
theorem actual_low_horizontal_contour_injOn {ι:Type}{X:Set ℂ}
    {N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys X N P h)(L:LowSystem H)(i:ι){r:ℝ}(hr:0<r)(hrk:r<L.k i):
    InjOn (fun t:ℝ=>P i ((t:ℂ)+(r:ℂ)*I)) (Ioo (0:ℝ) 1):=by
  intro x hx y hy he
  have hX:(x:ℂ)+(r:ℂ)*I∈S (L.k i):=by simp [S,hr,hrk]
  have hY:(y:ℂ)+(r:ℂ)*I∈S (L.k i):=by simp [S,hr,hrk]
  obtain ⟨j,hj⟩:=L.fibers i _ hX _ hY he
  have hReal:y=x+(j:ℝ):=by
    have h:=congrArg Complex.re hj
    simpa using h
  have hlo:(-1:ℝ)<(j:ℝ):=by linarith [hx.2,hy.1]
  have hhi:(j:ℝ)<1:=by linarith [hy.2,hx.1]
  have hjlo:(-1:ℤ)<j:=by exact_mod_cast hlo
  have hjhi:j<(1:ℤ):=by exact_mod_cast hhi
  have hj0:j=0:=by omega
  rw [hj0,Int.cast_zero,add_zero] at hReal
  exact hReal.symm

/-- If two actual continuous lifts of the same full target contour
meet at one parameter, covering uniqueness makes their complete
physical traces equal. No choice of ideal end labels is involved. -/
theorem actual_sewn_equal_contour_lifts_of_meet
    {d t e:ℕ}{c:ℂ}{Y Y' K K':Set ℂ}{A:FilledEnd Y K}{B:FilledEnd Y' K'}
    {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)
    (C q₁ q₂:ℝ→ℂ)(hC:∀u,C u∈target R)
    (h₁:Continuous q₁)(h₂:Continuous q₂)
    (hQ₁:∀u,q₁ u∈A.D∧R.G (q₁ u)=C u)
    (hQ₂:∀u,q₂ u∈A.D∧R.G (q₂ u)=C u)
    {u:ℝ}(hu:q₁ u=q₂ u):q₁=q₂:=by
  let f:ℝ→source R:=fun v=>⟨q₁ v,(hQ₁ v).1,by rw [mem_preimage, (hQ₁ v).2]; exact hC v⟩
  let g:ℝ→source R:=fun v=>⟨q₂ v,(hQ₂ v).1,by rw [mem_preimage, (hQ₂ v).2]; exact hC v⟩
  have hf:Continuous f:=h₁.subtype_mk _
  have hg:Continuous g:=h₂.subtype_mk _
  have hEq:proj R∘f=proj R∘g:=funext fun v=>Subtype.ext
    ((hQ₁ v).2.trans (hQ₂ v).2.symm)
  have hSame:f=g:=D.cover.eq_of_comp_eq hf hg hEq u (Subtype.ext hu)
  exact funext fun v=>congrArg Subtype.val (congrFun hSame v)

end GeneralMultibrot.ActualALSewnRegularContourSeparation

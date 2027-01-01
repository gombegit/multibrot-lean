/- Recovery reconstruction: lift the genuine fixed outer collar
retraction to the same entire upper covering. It fixes every
enlarged island point, preserves fine-island exclusions and the
chosen actual outer support, and restricts the already built
literal physical passage homotopies to that support. -/
module
public import GeneralMultibrot.ActualALSewnOuterArch
public import GeneralMultibrot.ActualALSewnRetainedPassages
public import Mathlib.Topology.Homotopy.Lifting
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperCollarGeometry GeneralMultibrot.ActualALSewnUpperArch
open GeneralMultibrot.ActualALSewnOuterArch GeneralMultibrot.RouteOrder
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnUpperOuterRetraction
set_option maxHeartbeats 3000000
local notation "I₀"=>unitInterval
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable {S:Type}[TopologicalSpace S][T2Space S]
variable (G:S→target R)(hG:IsCoveringMap G)
variable [Finite (Isl Q G)]
variable {V:Set (target R)}
variable (T:C(I₀×target R,target R))(h0:∀x,T (0,x)=x)(h1:∀x,T (1,x)∈V)
variable (hPres:∀s x,x∈V→T (s,x)∈V)
variable (hFix:∀i s x,x∈Q.large i→T (s,x)=x)
variable (hAvoid:∀s x,(∀i,x∉Q.large i)→∀i,T (s,x)∉Q.large i)
local notation "W"=>G⁻¹'V

include T h0 h1 hPres hFix hAvoid in
/-- Exact upper physical retraction with all local enlarged islands
fixed pointwise and all forbidden-island surfaces preserved. -/
theorem actual_upper_outer_retraction:
    ∃L:C(I₀×S,S),(∀x,L (0,x)=x)∧(∀x,L (1,x)∈W)∧
      (∀s x,x∈W→L (s,x)∈W)∧
      (∀I:Isl Q G,∀s x,x∈I.2.val→L (s,x)=x)∧
      (∀J:Set (Isl Q G),∀s x,x∈(arch Q G hG).S J→L (s,x)∈(arch Q G hG).S J)∧
      ∀J:Set (Isl Q G),∀s x,x∈(archOn Q G hG W).S J→L (s,x)∈(archOn Q G hG W).S J:=by
  let F:C(I₀×S,target R):=T.comp ⟨fun q=>(q.1,G q.2),continuous_fst.prodMk (hG.continuous.comp continuous_snd)⟩
  have hF0:∀x,F (0,x)=G x:=fun x=>h0 _
  let L:=hG.liftHomotopy F (ContinuousMap.id S) hF0
  have hL0(x:S):L (0,x)=x:=hG.liftHomotopy_zero F (ContinuousMap.id S) hF0 x
  have hL(s:I₀)(x:S):G (L (s,x))=T (s,G x):=congrFun (hG.liftHomotopy_lifts F (ContinuousMap.id S) hF0) _
  have hLfix(i:ZMod p)(x:S)(hx:G x∈Q.large i):∀s:I₀,L (s,x)=x:=by
    have he:(fun s:I₀=>L (s,x))=fun _=>x:=by
      refine hG.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const ?_ 0 (hL0 x)
      funext s
      change G (L (s,x))=G x
      rw[hL,hFix i s (G x) hx]
    exact congrFun he
  have hPresS(J:Set (Isl Q G))(s:I₀)(x:S)(hx:x∈(arch Q G hG).S J):
      L (s,x)∈(arch Q G hG).S J:=by
    by_cases hP:∃i,G x∈Q.large i
    · obtain ⟨i,hi⟩:=hP
      rw[hLfix i x hi s]
      exact hx
    · have hNo:∀i,G x∉Q.large i:=not_exists.mp hP
      apply (Arch.mem_S _).2
      refine ⟨trivial,?_⟩
      intro I hI hBad
      have hMem:G (L (s,x))∈Q.large I.1:=actual_island_component_sub Q G I hBad.1
      rw[hL] at hMem
      exact hAvoid s (G x) hNo I.1 hMem
  refine ⟨L,hL0,fun x=>by change G (L (1,x))∈V;rw[hL];exact h1 _,
    fun s x hx=>by change G (L (s,x))∈V;rw[hL];exact hPres s _ hx,
    fun I s x hx=>hLfix I.1 x (actual_island_component_sub Q G I hx) s,hPresS,?_⟩
  intro J s x hx
  exact ⟨by change G (L (s,x))∈V;rw[hL];exact hPres s _ hx.1,
    (hPresS J s x ⟨trivial,hx.2⟩).2⟩

/-- Any old full-surface physical passage homotopy may be restricted
to the selected outer support by its genuine lifted outer retraction.
No homotopy outside the actual bounded arch is being counted. -/
theorem actual_restrict_pas_outer (L:C(I₀×S,S))(hL0:∀x,L (0,x)=x)
    (hL1:∀x,L (1,x)∈W)(hLW:∀s x,x∈W→L (s,x)∈W)
    (hLf:∀I:Isl Q G,∀s x,x∈I.2.val→L (s,x)=x)
    (hLS:∀J:Set (Isl Q G),∀s x,x∈(arch Q G hG).S J→L (s,x)∈(arch Q G hG).S J)
    (hLWS:∀J:Set (Isl Q G),∀s x,x∈(archOn Q G hG W).S J→L (s,x)∈(archOn Q G hG W).S J)
    {I:Isl Q G}{a b:I₀→S}(hA:∀s,a s∈I.2.val)(hBW:∀s,b s∈W)
    (hHom:Hom ((arch Q G hG).S {I}) {b 0} {b 1} a b):
    Hom ((archOn Q G hG W).S {I}) {b 0} {b 1} a b:=by
  obtain ⟨H,hH,hHS,hH0,hH1,hHa,hHb⟩:=hHom.exists_map
  have haEnds:∀s,L (s,b 0)=b 0∧L (s,b 1)=b 1:=by
    have hB0:a 0=b 0:=(hHa 0).symm.trans (hH0 0)
    have hB1:a 1=b 1:=(hHa 1).symm.trans (hH1 0)
    intro s
    exact ⟨hLf I s (b 0) (hB0 ▸ hA 0),hLf I s (b 1) (hB1 ▸ hA 1)⟩
  let J:I₀×I₀→S:=fun st=>L (1,H st)
  have hJ:Continuous J:=L.continuous.comp (continuous_const.prodMk hH)
  have hJS(st:I₀×I₀):J st∈(archOn Q G hG W).S {I}:=
    ⟨hL1 _,(hLS {I} 1 _ (hHS st)).2⟩
  have hJa(s:I₀):J (0,s)=a s:=by dsimp[J];rw[hHa,hLf I 1 _ (hA s)]
  have hJb(s:I₀):J (1,s)=L (1,b s):=by dsimp[J];rw[hHb]
  have hJhom:=Hom.of_map (B:={b 0}) (B':={b 1}) (H:=J) hJ hJS
    (fun s=>by change J (s,0)=b 0;dsimp[J];rw[show H (s,0)=b 0 from hH0 s,(haEnds 1).1])
    (fun s=>by change J (s,1)=b 1;dsimp[J];rw[show H (s,1)=b 1 from hH1 s,(haEnds 1).2])
  have hAb:Hom ((archOn Q G hG W).S {I}) {b 0} {b 1} a (fun s=>L (1,b s)):=by
    simpa only[hJa,hJb] using hJhom
  have hbC:Continuous b:=by
    have h:=hH.comp ((continuous_const (y:=(1:I₀))).prodMk continuous_id)
    exact h.congr hHb
  have hbS(s:I₀):b s∈(archOn Q G hG W).S {I}:=
    ⟨hBW s,(hHb s ▸ hHS (1,s)).2⟩
  let T₀:I₀×I₀→S:=fun st=>L (st.1,b st.2)
  have hT:=Hom.of_map (B:={b 0}) (B':={b 1}) (H:=T₀) (L.continuous.comp (continuous_fst.prodMk (hbC.comp continuous_snd)))
    (fun st=>hLWS {I} st.1 _ (hbS st.2)) (fun s=>(haEnds s).1) (fun s=>(haEnds s).2)
  have hB:Hom ((archOn Q G hG W).S {I}) {b 0} {b 1} b (fun s=>L (1,b s)):=by
    simpa[T₀,hL0] using hT
  exact hAb.trans hB.symm
end GeneralMultibrot.ActualALSewnUpperOuterRetraction

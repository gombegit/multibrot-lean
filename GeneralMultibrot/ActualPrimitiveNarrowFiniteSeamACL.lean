/- Exact previously checked baseline proof with narrower direct QC/ACL imports and a distinct namespace. -/
/- Actual finite-seam absolute-continuity gluing.  Interior local AC
alone is not enough at the endpoints; use genuine line integrability
of the derivative and continuity to pass through those finitely many
seam contacts.  This avoids an unjustified global Lipschitz premise. -/
module
public import GeneralMultibrot.ActualPrimitiveNarrowSewingCore
public import NoWanderingDomains.QC.LengthArea.CurveConcat
public import GeneralMultibrot.TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
public import GeneralMultibrot.TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
namespace GeneralMultibrot.ActualPrimitiveNarrowFiniteSeamACL
set_option maxHeartbeats 3200000

lemma actual_AC_glue_local_complex {f:ℝ→ℂ}{a b:ℝ}(hab:a≤b)
    (h:∀x∈Icc a b,∃p q:ℝ,p<x∧x<q∧AbsolutelyContinuousOnInterval f p q):
    AbsolutelyContinuousOnInterval f a b:=by
  choose p q hp hq hac using h
  obtain ⟨t,t0,tm,⟨m,hm⟩,ht⟩:=exists_monotone_Icc_subset_open_cover_Icc hab
    (c:=fun x:Icc a b=>Subtype.val ⁻¹' Ioo (p x x.2) (q x x.2))
    (fun x=>isOpen_Ioo.preimage continuous_subtype_val)
    (fun x _=>mem_iUnion.2 ⟨x,hp x x.2,hq x x.2⟩)
  have key:∀n,AbsolutelyContinuousOnInterval f a (t n:ℝ):=by
    intro n
    induction n with
    | zero=>rw [t0]
    | succ n ih=>
      have h2:(t n:ℝ)≤t (n+1):=tm n.le_succ
      obtain ⟨x,hx⟩:=ht n
      have e1:(t n:ℝ)∈Ioo (p x x.2) (q x x.2):=hx ⟨le_rfl,tm n.le_succ⟩
      have e2:(t (n+1):ℝ)∈Ioo (p x x.2) (q x x.2):=hx ⟨tm n.le_succ,le_rfl⟩
      exact ih.trans
        ((hac x x.2).mono (by
          rw [uIcc_of_le h2,uIcc_of_le ((hp x x.2).trans (hq x x.2)).le]
          exact Icc_subset_Icc e1.1.le e2.2.le))
  have he:=key m
  rwa [hm m le_rfl] at he

/-- A continuous complex function, locally AC at every interior
point of an interval, with one integrable classical line derivative,
is AC on its entire closed interval. -/
theorem actual_AC_across_open_interval_endpoints {f g:ℝ→ℂ}{a b:ℝ}(hab:a<b)
    (hf:Continuous f)(hg:IntervalIntegrable g volume a b)
    (hD:∀ᵐ t:ℝ,HasDerivAt f (g t) t)
    (hLocal:∀x∈Ioo a b,∃p q:ℝ,p<x∧x<q∧AbsolutelyContinuousOnInterval f p q):
    AbsolutelyContinuousOnInterval f a b:=by
  let c:ℝ:=(a+b)/2
  have hc:c∈Ioo a b:=by dsimp [c];constructor <;> linarith
  let F:ℝ→ℂ:=fun x=>f c+∫ t in c..x,g t
  have hF:AbsolutelyContinuousOnInterval F a b:=(LipschitzWith.const (f c)).lipschitzOnWith.absolutelyContinuousOnInterval.add
    (hg.absolutelyContinuousOnInterval_intervalIntegral' (c:=c) (by rw [uIcc_of_le hab.le];exact ⟨hc.1.le,hc.2.le⟩))
  have hEq:EqOn F f (Ioo a b):=by
    intro x hx
    have hAC:AbsolutelyContinuousOnInterval f c x:=by
      have hL:∀v∈uIcc c x,∃p q:ℝ,p<v∧v<q∧AbsolutelyContinuousOnInterval f p q:=by
        intro v hv
        apply hLocal v
        rw [mem_uIcc] at hv
        rcases hv with hv|hv <;> constructor <;> linarith [hv.1,hv.2,hc.1,hc.2,hx.1,hx.2]
      rcases le_total c x with hcx|hxc
      · exact actual_AC_glue_local_complex hcx (fun v hv=>hL v ((uIcc_of_le hcx).symm ▸ hv))
      · exact (actual_AC_glue_local_complex hxc (fun v hv=>hL v ((uIcc_of_ge hxc).symm ▸ hv))).symm
    have hIntegral: (∫ t in c..x,g t)=f x-f c:=
      hAC.integral_eq_sub_of_ae_hasDerivAt (hD.mono fun t ht _=>ht)
    change f c+(∫ t in c..x,g t)=f x
    rw [hIntegral];ring
  have hFcont:ContinuousOn F (Icc a b):=by
    have := hF.continuousOn
    simpa only [uIcc_of_le hab.le] using this
  have hEqClosed:EqOn F f (Icc a b):=
    hEq.of_subset_closure hFcont hf.continuousOn Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  refine hF.congr ?_
  simpa only [uIcc_of_le hab.le] using hEqClosed

/-- Finite seam times can be joined exactly once by the true
absolute-continuity union lemma. -/
theorem actual_AC_from_finite_seam {f:ℝ→ℂ}{E:Set ℝ}(hE:E.Finite)
    (hInterior:∀a b:ℝ,a<b→Disjoint (Ioo a b) E→AbsolutelyContinuousOnInterval f a b):
    ∀a b:ℝ,AbsolutelyContinuousOnInterval f a b:=by
  classical
  have hAux(S:Finset ℝ)(a b:ℝ)(hab:a≤b)(hS:E∩Ioo a b⊆S):
      AbsolutelyContinuousOnInterval f a b:=by
    induction S using Finset.induction_on generalizing a b with
    | empty=>
      by_cases he:a=b
      · subst b;exact AbsolutelyContinuousOnInterval.refl _ _
      apply hInterior a b (lt_of_le_of_ne hab he)
      exact disjoint_left.2 fun z hz hzE=>by have h:=hS ⟨hzE,hz⟩;simpa using h
    | @insert p S hp ih=>
      by_cases hP:p∈E∩Ioo a b
      · have hL:E∩Ioo a p⊆S:=by
          intro z hz
          have hm:=hS ⟨hz.1,⟨hz.2.1,hz.2.2.trans hP.2.2⟩⟩
          exact (Finset.mem_insert.1 hm).resolve_left hz.2.2.ne
        have hR:E∩Ioo p b⊆S:=by
          intro z hz
          have hm:=hS ⟨hz.1,⟨hP.2.1.trans hz.2.1,hz.2.2⟩⟩
          exact (Finset.mem_insert.1 hm).resolve_left hz.2.1.ne'
        exact (ih a p hP.2.1.le hL).trans (ih p b hP.2.2.le hR)
      · refine ih a b hab ?_
        intro z hz
        exact (Finset.mem_insert.1 (hS hz)).resolve_left (fun he=>hP (he ▸ hz))
  intro a b
  have hS(x y:ℝ):E∩Ioo x y⊆hE.toFinset:=fun z hz=>hE.mem_toFinset.2 hz.1
  rcases le_total a b with h|h
  · exact hAux hE.toFinset a b h (hS a b)
  · exact (hAux hE.toFinset b a h (hS b a)).symm

end GeneralMultibrot.ActualPrimitiveNarrowFiniteSeamACL

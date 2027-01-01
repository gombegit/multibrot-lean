/- Recovery reconstruction: an actual escaping maximal vertical
lift has a compact window from a genuine primary interior to the
true outer interior, strictly below its maximal height. All points
there retain the literal original height, not a reparameter reset. -/
module
public import GeneralMultibrot.ActualALEscapeNullRegistry
public import GeneralMultibrot.ActualPrimitiveEscapeTrim
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory Metric
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualPrimitiveEscapeTrim
namespace GeneralMultibrot.ActualALEscapeWindowRegistry
set_option maxHeartbeats 2800000
variable {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}(A:MarkedInitialLift B q f D)
variable {ι:Type}(Λ:Arch ℂ ι)(Prim:Finset ι)(J:ι)(hJ:J∉Prim)
variable (hDom:Λ.W=D)

def leaf (x:ℝ):ℝ→ℂ:=fun t=>A.endpoint (linePt x t)
def test (x l r:ℝ):Prop:=
  0<l∧l<r∧linePt x r∈A.Good∧
  (∃i∈Prim,leaf A x l∈Λ.intr i)∧leaf A x r∈Λ.intr J

theorem actual_window_exists {x τ:ℝ}(hτ:0<τ)(hτ1:τ≤1)
    (hFiber:fiber A x=Ioo 0 τ)
    (hEscape:∀C:Set ℂ,IsCompact C→C⊆D→∀ᶠ t:ℝ in 𝓝[<] τ,leaf A x t∉C)
    {C:Set ℂ}(hCc:IsCompact C)(hCD:C⊆D)(hOut:Cᶜ⊆Λ.intr J)
    (hStart:∃ε>0,∀t∈Ioo (0:ℝ) ε,∃i∈Prim,leaf A x t∈Λ.intr i):
    ∃l r:ℚ,test A Λ Prim J x l r:=by
  obtain ⟨ε,hε,hE⟩:=hStart
  obtain ⟨s,hs,hs'⟩:=exists_rat_btwn (show (0:ℝ)<min ε (τ/2) from lt_min hε (half_pos hτ))
  have hs0:(0:ℝ)<(s:ℝ):=hs
  have hsτ:(s:ℝ)<τ:=hs'.trans_le ((min_le_right _ _).trans (half_le_self hτ.le))
  have hsPrim:∃i∈Prim,leaf A x (s:ℝ)∈Λ.intr i:=
    hE _ ⟨hs,hs'.trans_le (min_le_left _ _)⟩
  have hEarly : ∀ᶠ t : ℝ in 𝓝[<] τ, t∈Ioo (s:ℝ) τ := Ioo_mem_nhdsLT hsτ
  have hEv:∀ᶠ t:ℝ in 𝓝[<] τ,t∈Ioo (s:ℝ) τ∧leaf A x t∉C:=
    hEarly.and (hEscape C hCc hCD)
  obtain ⟨t,ht,hC⟩:=hEv.exists
  have htGood:linePt x t∈A.Good:=by
    change t∈fiber A x
    rw[hFiber]
    exact ⟨hs0.trans ht.1,ht.2⟩
  have hLeaf:ContinuousOn (leaf A x) (Ioo (0:ℝ) τ):=
    A.actual_partial_lift_open_holomorphic.2.2.1.continuousOn.comp
      (linePt_continuous x).continuousOn (fun y hy=>show y∈fiber A x from hFiber.symm ▸ hy)
  have hCt:ContinuousAt (leaf A x) t:=hLeaf.continuousAt (isOpen_Ioo.mem_nhds ⟨hs0.trans ht.1,ht.2⟩)
  have hN:leaf A x ⁻¹'Λ.intr J∈𝓝 t:=hCt.preimage_mem_nhds ((Λ.io J).mem_nhds (hOut hC))
  obtain ⟨u,hu,hU⟩:=Metric.mem_nhds_iff.1 hN
  have hp:0<min u (τ-t):=lt_min hu (sub_pos.2 ht.2)
  obtain ⟨r,hr,hr'⟩:=exists_rat_btwn (show t<t+min u (τ-t)/2 from by linarith)
  have hrτ:(r:ℝ)<τ:=by linarith[min_le_right u (τ-t)]
  have hrDist:(r:ℝ)∈ball t u:=by
    rw[mem_ball,Real.dist_eq,abs_of_pos (sub_pos.2 hr)]
    linarith[min_le_left u (τ-t)]
  have hrGood:linePt x (r:ℝ)∈A.Good:=by
    change (r:ℝ)∈fiber A x
    rw[hFiber]
    exact ⟨hs0.trans (ht.1.trans hr),hrτ⟩
  exact ⟨s,r,hs,ht.1.trans hr,hrGood,hsPrim,hU hrDist⟩

/-- A countable concrete rational window search is measurable. No
arbitrary measurable choice of paths or contact times is assumed. -/
theorem actual_first_window_measurable {S:Set ℝ}(hS:MeasurableSet S)
    (hFind:∀x:S,∃l r:ℚ,test A Λ Prim J x.val l r):
    ∃l r:S→ℝ,Measurable l∧Measurable r∧∀x:S,test A Λ Prim J x.val (l x) (r x):=by
  obtain ⟨u,hu⟩:=exists_surjective_nat (ℚ×ℚ)
  let P(n:ℕ):Set S:={x|test A Λ Prim J x.val (u n).1 (u n).2}
  have hPm(n:ℕ):MeasurableSet (P n):=by
    unfold P test
    have hE(t:ℝ):Measurable (fun x:S=>leaf A x.val t):=A.actual_endpoint_measurable.comp
      (show Measurable (fun x:S=>linePt x.val t) from by unfold linePt;fun_prop)
    have hGood:MeasurableSet {x:S|linePt x.val (u n).2∈A.Good}:=
      A.actual_partial_lift_open_holomorphic.1.measurableSet.preimage (by unfold linePt;fun_prop)
    have hPrim:MeasurableSet {x:S|∃i∈Prim,leaf A x.val (u n).1∈Λ.intr i}:=by
      rw[show {x:S|∃i∈Prim,leaf A x.val (u n).1∈Λ.intr i}=
         ⋃i∈Prim,{x:S|leaf A x.val (u n).1∈Λ.intr i} from by ext x;simp]
      exact Finset.measurableSet_biUnion _ (fun i hi=>(Λ.io i).measurableSet.preimage (hE _))
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (hGood.inter (hPrim.inter ((Λ.io J).measurableSet.preimage (hE _)))))
  have hEx(x:S):∃n,x∈P n:=by
    obtain ⟨l,r,h⟩:=hFind x
    obtain ⟨n,hn⟩:=hu (l,r)
    exact ⟨n,by dsimp[P];rw[hn];exact h⟩
  let N:S→ℕ:=fun x=>Nat.find (hEx x)
  have hNm:Measurable N:=by
    apply measurable_to_countable'
    intro n
    have he:N⁻¹'{n}=P n\⋃i<n,P i:=by
      ext x
      constructor
      · intro hx
        have hx':N x=n:=hx
        refine ⟨hx' ▸ Nat.find_spec (hEx x),?_⟩
        intro hh
        obtain ⟨i,hi,hxP⟩:=mem_iUnion₂.1 hh
        have hN' : Nat.find (hEx x) = n := hx'
        exact Nat.find_min (hEx x) (by rw[hN']; exact hi) hxP
      · intro hx
        have hle:N x≤n:=Nat.find_min' (hEx x) hx.1
        by_contra hh
        have hlt:N x<n:=lt_of_le_of_ne hle hh
        exact hx.2 (mem_iUnion₂.2 ⟨N x,hlt,Nat.find_spec (hEx x)⟩)
    rw[he]
    exact (hPm n).diff (MeasurableSet.iUnion fun i=>MeasurableSet.iUnion fun _=>hPm i)
  let l:S→ℝ:=fun x=>(u (N x)).1
  let r:S→ℝ:=fun x=>(u (N x)).2
  exact ⟨l,r,(measurable_of_countable (fun n:ℕ=>((u n).1:ℝ))).comp hNm,(measurable_of_countable (fun n:ℕ=>((u n).2:ℝ))).comp hNm,
    fun x=>Nat.find_spec (hEx x)⟩

theorem actual_first_window_measurable_enum {S:Set ℝ}(hS:MeasurableSet S)
    (hFind:∀x:S,∃l r:ℚ,test A Λ Prim J x.val l r):
    ∃u:ℕ→ℚ×ℚ,∃N:S→ℕ,Measurable N∧∀x:S,test A Λ Prim J x.val (u (N x)).1 (u (N x)).2:=by
  obtain ⟨u,hu⟩:=exists_surjective_nat (ℚ×ℚ)
  let P(n:ℕ):Set S:={x|test A Λ Prim J x.val (u n).1 (u n).2}
  have hPm(n:ℕ):MeasurableSet (P n):=by
    unfold P test
    have hE(t:ℝ):Measurable (fun x:S=>leaf A x.val t):=A.actual_endpoint_measurable.comp
      (show Measurable (fun x:S=>linePt x.val t) from by unfold linePt;fun_prop)
    have hGood:MeasurableSet {x:S|linePt x.val (u n).2∈A.Good}:=
      A.actual_partial_lift_open_holomorphic.1.measurableSet.preimage (by unfold linePt;fun_prop)
    have hPrim:MeasurableSet {x:S|∃i∈Prim,leaf A x.val (u n).1∈Λ.intr i}:=by
      rw[show {x:S|∃i∈Prim,leaf A x.val (u n).1∈Λ.intr i}=
         ⋃i∈Prim,{x:S|leaf A x.val (u n).1∈Λ.intr i} from by ext x;simp]
      exact Finset.measurableSet_biUnion _ (fun i hi=>(Λ.io i).measurableSet.preimage (hE _))
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (hGood.inter (hPrim.inter ((Λ.io J).measurableSet.preimage (hE _)))))
  have hEx(x:S):∃n,x∈P n:=by
    obtain ⟨l,r,h⟩:=hFind x
    obtain ⟨n,hn⟩:=hu (l,r)
    exact ⟨n,by dsimp[P];rw[hn];exact h⟩
  let N:S→ℕ:=fun x=>Nat.find (hEx x)
  have hNm:Measurable N:=by
    apply measurable_to_countable'
    intro n
    have he:N⁻¹'{n}=P n\⋃i<n,P i:=by
      ext x
      constructor
      · intro hx
        have hx':N x=n:=hx
        refine ⟨hx' ▸ Nat.find_spec (hEx x),?_⟩
        intro hh
        obtain ⟨i,hi,hxP⟩:=mem_iUnion₂.1 hh
        have hN' : Nat.find (hEx x) = n := hx'
        exact Nat.find_min (hEx x) (by rw[hN']; exact hi) hxP
      · intro hx
        have hle:N x≤n:=Nat.find_min' (hEx x) hx.1
        by_contra hh
        have hlt:N x<n:=lt_of_le_of_ne hle hh
        exact hx.2 (mem_iUnion₂.2 ⟨N x,hlt,Nat.find_spec (hEx x)⟩)
    rw[he]
    exact (hPm n).diff (MeasurableSet.iUnion fun i=>MeasurableSet.iUnion fun _=>hPm i)
  exact ⟨u,N,hNm,fun x=>Nat.find_spec (hEx x)⟩

end GeneralMultibrot.ActualALEscapeWindowRegistry

/- Actual finite square motion from the genuine linked critical path
space. Uniformly compact-supported ambient point motions come from
the explicit finite-bump theorem. No tuning or isotopy extension
premise. Reconstructed proof draft. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedConfigurationSquare
public import GeneralMultibrot.ActualPrimitiveSquareConfigurationMotion
public import GeneralMultibrot.ActualPrimitiveLinkedRootChain
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveLinkedConfigurationSquare
open GeneralMultibrot.ActualPrimitiveSquareConfigurationMotion
open GeneralMultibrot.ActualPrimitiveLinkedRootChain
namespace GeneralMultibrot.ActualPrimitiveLinkedMotionBuild
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
local notation "I" => unitInterval

def clamp(t:ℝ):I:=⟨max 0 (min 1 t),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
theorem clamp_cont:Continuous clamp:=((continuous_const.max (continuous_const.min continuous_id))).subtype_mk _
theorem clamp_mem {s:ℝ}(hs:s∈Icc (0:ℝ) 1):clamp s=⟨s,hs⟩:=Subtype.ext (by simp[clamp,min_eq_right hs.2,max_eq_right hs.1])

theorem actual_linked_motion {d p:ℕ}(hp:0<p){a c:ℂ}{V:Set ℂ}
    (hL:Linked d p c V a)(E:ℂ≃ₜ↥V)
    (hAvoid:∀i:Fin p,0 < i.val → criticalOrbit d c i.val∉V)
    (γ₀:C(I,ℂ))(hγ:(c,γ₀)∈MarkedPaths d p)(hγV:range γ₀⊆V):
    ∃M:Motion d p a c,∀(t:ℝ)(ht:t∈Icc (0:ℝ) 1),M.Γ (0,t)=γ₀ ⟨t,ht⟩:=by
  obtain ⟨cc,Γ,hcc,hΓ,hcc0,hcc1,hConfig,hΓ0,hΓ1,hAvoid',hΓstart,hΓend⟩:=
    actual_linked_configuration_square hL E hAvoid γ₀ hγ hγV
  let y:I×I→Fin p→ℂ:=fun q i=>if i.val=0 then Γ q else criticalOrbit d (cc q.1) i.val
  have hy(i:Fin p):Continuous (fun q=>y q i):=by
    by_cases he:i.val=0
    · simpa[y,he] using hΓ
    · simpa[y,he,Function.comp_def] using (continuous_criticalOrbit d i.val).comp (hcc.comp continuous_fst)
  have hI(q:I×I):Injective (y q):=by
    intro i j h
    by_cases hi:i.val=0 <;> by_cases hj:j.val=0
    · exact Fin.ext (hi.trans hj.symm)
    · exfalso
      exact hAvoid' q.1 q.2 j (Nat.pos_of_ne_zero hj) (by simpa[y,hi,hj] using h)
    · exfalso
      exact hAvoid' q.1 q.2 i (Nat.pos_of_ne_zero hi) (by simpa[y,hi,hj] using h.symm)
    · by_contra hne
      exact (hConfig q.1).1 i j hne (by simpa[y,hi,hj] using h)
  obtain ⟨H,J,R,hR,hH,hJ,hLeft,hRight,hM,hBase,hFar⟩:=actual_square_configuration_motion y hy hI
  let T:ℝ × ℝ→I×I:=fun q=>(clamp q.1,clamp q.2)
  have hT:Continuous T:=(clamp_cont.comp continuous_fst).prodMk (clamp_cont.comp continuous_snd)
  let Θ:(ℝ × ℝ) × ℂ→ℂ:=fun q=>H (T q.1,q.2)
  let Ξ:(ℝ × ℝ) × ℂ→ℂ:=fun q=>J (T q.1,q.2)
  have hΘ:Continuous Θ:=hH.comp ((hT.comp continuous_fst).prodMk continuous_snd)
  have hΞ:Continuous Ξ:=hJ.comp ((hT.comp continuous_fst).prodMk continuous_snd)
  have hY0(i:Fin p):y ((1:I),(0:I)) i=criticalOrbit d a i.val:=by
    by_cases he:i.val=0
    · simp[y,he,hΓ0]
    · simp[y,he,hcc1]
  let M:Motion d p a c:=
    {cc:=cc∘clamp
     Γ:=Γ∘T
     Θ:=Θ
     J:=Ξ
     ccCont:=hcc.comp clamp_cont
     ΘCont:=hΘ
     JCont:=hΞ
     cc0:=by change cc (clamp 0)=c;rw[clamp_mem (by simp)];exact hcc0
     cc1:=by change cc (clamp 1)=a;rw[clamp_mem (by simp)];exact hcc1
     γ0:=fun s hs=>by change Γ (clamp s,clamp 0)=0;rw[clamp_mem (show (0:ℝ)∈Icc (0:ℝ) 1 by simp)];exact hΓ0 _
     γ1:=fun s hs=>by change Γ (clamp s,clamp 1)=criticalOrbit d (cc (clamp s)) p;rw[clamp_mem (show (1:ℝ)∈Icc (0:ℝ) 1 by simp)];exact hΓ1 _
     γconst:=fun t ht=>by change Γ (clamp 1,clamp t)=0;rw[clamp_mem (show (1:ℝ)∈Icc (0:ℝ) 1 by simp)];exact hΓend _
     left:=fun s t z=>hLeft _ _
     right:=fun s t z=>hRight _ _
     base:=fun z=>by change H ((clamp 1,clamp 0),z)=z;rw[clamp_mem (show (1:ℝ)∈Icc (0:ℝ) 1 by simp),clamp_mem (show (0:ℝ)∈Icc (0:ℝ) 1 by simp)];exact hBase _
     zero:=fun s hs t ht=>by
       let i:Fin p:=⟨0,hp⟩
       have hm:=hM (T (s,t)) i
       rw[hY0] at hm
       simpa[y,i,Θ,T] using hm
     marks:=fun s hs t ht i hi hip=>by
       let k:Fin p:=⟨i,hip⟩
       have hm:=hM (T (s,t)) k
       rw[hY0] at hm
       simpa[y,k,Θ,T,Nat.ne_of_gt hi] using hm}
  refine ⟨M,?_⟩
  intro t ht
  change Γ (clamp 0,clamp t)=γ₀ ⟨t,ht⟩
  rw[clamp_mem (show (0:ℝ)∈Icc (0:ℝ) 1 by simp),clamp_mem ht]
  exact hΓstart _

end GeneralMultibrot.ActualPrimitiveLinkedMotionBuild

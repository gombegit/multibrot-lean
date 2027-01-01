/- RECONSTRUCTED AFTER CLOUD RECOVERY (unverified). Actual Conc
from a literal ordered raw subdivision with genuine fixed-endpoint
bridge homotopies into newly filled physical disks. -/
module
public import GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
public import GeneralMultibrot.ActualPrimitiveConcJoinClass
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
namespace GeneralMultibrot.ActualPrimitiveBlockRealization
set_option Elab.async false
set_option maxHeartbeats 3500000
local notation "I₀"=>unitInterval
variable {X:Type*}[TopologicalSpace X][T2Space X]
/-- Exact continuous unit-square fixed-endpoint witness; by the
pinned RouteOrder.Hom.exists_map and of_map this is equivalent to
the actual route-system Hom with the two singleton end sets. The
route adapter (separate) preserves that full witness. -/
def JoinHom (F:Set X)(a b:C(I₀,X)):Prop:=
  ∃H:I₀×I₀→X,Continuous H∧(∀z,H z∈Fᶜ)∧
    (∀s:I₀,H (s,0)∈({a 0}:Set X))∧(∀s:I₀,H (s,1)∈({a 1}:Set X))∧
    (∀y:I₀,H (0,y)=a y)∧∀y:I₀,H (1,y)=b y

inductive BridgeCuts (γ:C(I₀,X))(F₀ F₁ J:Set X):
    I₀→I₀→List C(I₀,X)→Prop
  | single (a b:I₀)(hab:a<b)(hP:Proper F₁ (restrictPath γ a b)):
    BridgeCuts γ F₀ F₁ J a b [restrictPath γ a b]
  | cons (a s t b:I₀)(has:a<s)(hst:s≤t)(htb:t<b)
    (hP:Proper F₁ (restrictPath γ a s))
    (v:C(I₀,X))(hv:∀u,v u∈J)(hH:JoinHom F₀ (restrictPath γ s t) v)
    (L:List C(I₀,X))(ht:BridgeCuts γ F₀ F₁ J t b L):
    BridgeCuts γ F₀ F₁ J a b (restrictPath γ a s::L)

theorem actual_ordered_bridge_cuts (γ:C(I₀,X))(F₀ F₁ J:Set X)
    (l r:ℕ→I₀)(s n:ℕ)
    (hlt:∀u∈Icc s (s+n),l u<r u)
    (hAdj:∀u∈Ico s (s+n),r u≤l (u+1))
    (hp:∀u∈Icc s (s+n),Proper F₁ (restrictPath γ (l u) (r u)))
    (hJoin:∀u∈Ico s (s+n),∃v:C(I₀,X),(∀t,v t∈J)∧JoinHom F₀ (restrictPath γ (r u) (l (u+1))) v):
    BridgeCuts γ F₀ F₁ J (l s) (r (s+n))
      ((List.range' s (n+1)).map fun u=>restrictPath γ (l u) (r u)):=by
  induction n generalizing s with
  | zero=>
    simpa using BridgeCuts.single (γ:=γ) (F₀:=F₀) (J:=J) (l s) (r s)
      (hlt s (by simp)) (hp s (by simp))
  | succ n ih=>
    have hlt0:l s<r s:=hlt s ⟨le_rfl,by omega⟩
    have hA:r s≤l (s+1):=hAdj s ⟨le_rfl,by omega⟩
    have hLast:l (s+1)<r (s+(n+1)):=by
      have hChain:∀k≤n,l (s+1)≤l (s+1+k):=by
        intro k hk
        induction k with
        | zero=>simp
        | succ k ih=>
          have hkle:k≤n:=by omega
          exact (ih hkle).trans ((hlt (s+1+k) ⟨by omega,by omega⟩).le.trans
            (show r (s+1+k)≤l (s+1+(k+1)) by
              rw [show s+1+(k+1)=s+1+k+1 by omega]
              exact hAdj _ ⟨by omega,by omega⟩))
      rw [show s+(n+1)=s+1+n by omega]
      exact (hChain n le_rfl).trans_lt (hlt _ ⟨by omega,by omega⟩)
    have he:s+1+n=s+(n+1):=by omega
    have hTail:=ih (s+1)
      (fun u hu=>hlt u ⟨by have:=hu.1;omega,by have:=hu.2;omega⟩)
      (fun u hu=>hAdj u ⟨by have:=hu.1;omega,by have:=hu.2;omega⟩)
      (fun u hu=>hp u ⟨by have:=hu.1;omega,by have:=hu.2;omega⟩)
      (fun u hu=>hJoin u ⟨by have:=hu.1;omega,by have:=hu.2;omega⟩)
    rw [he] at hTail
    obtain ⟨v,hv,hH⟩:=hJoin s ⟨le_rfl,by omega⟩
    simpa only [List.range'_succ,List.map_cons] using
      BridgeCuts.cons (γ:=γ) (F₁:=F₁) (a:=l s) (s:=r s) (t:=l (s+1))
        (b:=r (s+(n+1))) hlt0 hA hLast (hp s ⟨le_rfl,by omega⟩) v hv hH _ hTail

/-- Keep the actual source path's time reparametrization and all moving
joins. The interior remains in the actual old physical exterior. -/
theorem actual_bridge_interval {γ:C(I₀,X)}{F₀ F₁ J:Set X}{a b:I₀}{L:List C(I₀,X)}
    (h:BridgeCuts γ F₀ F₁ J a b L)
    (hOld:∀u∈Ioo a b,γ u∉F₀):
    ∃f:C(I₀,I₀),f 0=a∧f 1=b∧(∀u,f u∈Icc a b)∧
      (∀u,u≠0→u≠1→f u∈Ioo a b)∧
      ∃K:C(I₀×I₀,X),K.curry 0=γ.comp f∧
        (∀s,K (s,0)=γ a∧K (s,1)=γ b)∧
        (∀s u,u≠0→u≠1→K (s,u)∉F₀)∧Conc J L (K.curry 1):=by
  induction h with
  | single a b hab hp=>
    let f:=lerpParam a b
    let K:C(I₀×I₀,X):=⟨fun z=>γ (f z.2),γ.continuous.comp (f.continuous.comp continuous_snd)⟩
    exact ⟨f,lerp_zero _ _,lerp_one _ _,lerp_mem hab.le,
      fun _ h0 h1=>lerp_strict hab h0 h1,K,rfl,
      fun _=>by simp [K,f],fun _ u h0 h1=>hOld _ (lerp_strict hab h0 h1),Conc.single _⟩
  | cons a s t b has hst htb hp v hv hH L hTail ih=>
    obtain ⟨f,hf0,hf1,hfM,hfS,K,hK0,hKEnds,hKInt,hKConc⟩:=
      ih (fun u hu=>hOld u ⟨(has.trans_le hst).trans hu.1,hu.2⟩)
    let f₁:=lerpParam a s
    let f₂:=lerpParam s t
    have e₁:f₁ 1=f₂ 0:=by simp [f₁,f₂]
    have e₂:f₂ 1=f 0:=by simp [f₂,hf0]
    let g:=glue f₁ f₂ f e₁ e₂
    have hg0:g 0=a:=by rw [show g=glue f₁ f₂ f e₁ e₂ from rfl,glue_zero];simp [f₁]
    have hg1:g 1=b:=by rw [show g=glue f₁ f₂ f e₁ e₂ from rfl,glue_one,hf1]
    have hgM(u:I₀):g u∈Icc a b:=by
      rcases glue_cases e₁ e₂ u with ⟨v,he,_⟩|⟨v,he⟩|⟨v,he,_⟩
      · rw [show g u=f₁ v from he]
        exact ⟨(lerp_mem has.le v).1,(lerp_mem has.le v).2.trans (hst.trans htb.le)⟩
      · rw [show g u=f₂ v from he]
        exact ⟨has.le.trans (lerp_mem hst v).1,(lerp_mem hst v).2.trans htb.le⟩
      · rw [show g u=f v from he]
        exact ⟨(has.le.trans hst).trans (hfM v).1,(hfM v).2⟩
    have hgS(u:I₀)(hu0:u≠0)(hu1:u≠1):g u∈Ioo a b:=by
      rcases glue_cases e₁ e₂ u with ⟨v,he,hv⟩|⟨v,he⟩|⟨v,he,hv⟩
      · rw [show g u=f₁ v from he]
        have hup:(f₁ v)<b:=(lerp_mem has.le v).2.trans_lt (hst.trans_lt htb)
        by_cases he:v=1
        · subst v;exact ⟨by simpa [f₁] using has,hup⟩
        · exact ⟨(lerp_strict has (hv hu0) he).1,hup⟩
      · rw [show g u=f₂ v from he]
        exact ⟨has.trans_le (lerp_mem hst v).1,(lerp_mem hst v).2.trans_lt htb⟩
      · rw [show g u=f v from he]
        have hlo:a<f v:=(has.trans_le hst).trans_le (hfM v).1
        by_cases he:v=0
        · subst v;exact ⟨hlo,by simpa [hf0] using htb⟩
        · exact ⟨hlo,(hfS v he (hv hu1)).2⟩
    obtain ⟨E,hEc,hEgood,hE0,hE1,hEstart,hEfinish⟩:=hH
    let E':C(I₀×I₀,X):=⟨E,hEc⟩
    let A:C(I₀×I₀,X):=⟨fun z=>γ (f₁ z.2),γ.continuous.comp (f₁.continuous.comp continuous_snd)⟩
    have h1:∀u,A.curry u 1=E'.curry u 0:=by
      intro u;change γ (f₁ 1)=E (u,0)
      rw [show f₁ 1=s from lerp_one _ _]
      exact (by simpa only [mem_singleton_iff,restrict_zero] using hE0 u : E (u,0)=γ s).symm
    have h2:∀u,E'.curry u 1=K.curry u 0:=by
      intro u;change E (u,1)=K (u,0)
      rw [(hKEnds u).1]
      simpa only [mem_singleton_iff,restrict_one] using hE1 u
    have hGc:=g3_cont (Y:=I₀) A.continuous E'.continuous K.continuous h1 h2
    let G:C(I₀×I₀,X):=⟨fun z=>g3 (A.curry z.1) (E'.curry z.1) (K.curry z.1) (3*(z.2:ℝ)-1),
      hGc.comp (f:=fun z:I₀×I₀=>(z.1,3*(z.2:ℝ)-1)) (by fun_prop)⟩
    have hG(u:I₀):G.curry u=glue (A.curry u) (E'.curry u) (K.curry u) (h1 u) (h2 u):=rfl
    refine ⟨g,hg0,hg1,hgM,hgS,G,?_,?_,?_,?_⟩
    · ext u
      change g3 (A.curry 0) (E'.curry 0) (K.curry 0) (3*(u:ℝ)-1)=
        γ (g3 f₁ f₂ f (3*(u:ℝ)-1))
      rw [show A.curry 0=γ.comp f₁ from rfl,hK0,show E'.curry 0=γ.comp f₂ from ContinuousMap.ext hEstart]
      unfold g3
      split_ifs <;> rfl
    · intro u
      have hL:(G.curry u) 0=γ a:=by
        rw [hG,glue_zero]
        change γ (f₁ 0)=γ a
        rw [show f₁ 0=a from lerp_zero _ _]
      have hR:(G.curry u) 1=γ b:=by rw [hG,glue_one];exact (hKEnds u).2
      exact ⟨hL,hR⟩
    · intro u z hz0 hz1
      rw [show G (u,z)=(G.curry u) z from rfl,hG]
      rcases glue_cases (h1 u) (h2 u) z with ⟨w,he,hw⟩|⟨w,he⟩|⟨w,he,hw⟩ <;> rw [he]
      · change γ (f₁ w)∉F₀
        apply hOld
        by_cases h:w=1
        · subst w;simpa [f₁] using ⟨has,hst.trans_lt htb⟩
        exact ⟨(lerp_strict has (hw hz0) h).1,(lerp_mem has.le w).2.trans_lt (hst.trans_lt htb)⟩
      · exact hEgood (u,w)
      · by_cases h:w=0
        · subst w;change K (u,0)∉F₀
          rw [(hKEnds u).1]
          exact hOld _ ⟨has.trans_le hst,htb⟩
        exact hKInt u w h (hw hz1)
    · have hv0:(restrictPath γ a s) 1=v 0:=by
        rw [restrict_one,←hEfinish 0]
        exact (by simpa only [mem_singleton_iff,restrict_zero] using hE0 1 : E (1,0)=γ s).symm
      have hv1:v 1=(K.curry 1) 0:=by
        rw [←hEfinish 1]
        change E (1,1)=K (1,0)
        rw [(hKEnds 1).1]
        simpa only [mem_singleton_iff,restrict_one] using hE1 1
      have hgLast:G.curry 1=glue (restrictPath γ a s) v (K.curry 1) hv0 hv1:=by
        ext w
        change g3 (A.curry 1) (E'.curry 1) (K.curry 1) (3*(w:ℝ)-1)=
          g3 (restrictPath γ a s) v (K.curry 1) (3*(w:ℝ)-1)
        rw [show A.curry 1=restrictPath γ a s from rfl,show E'.curry 1=v from ContinuousMap.ext hEfinish]
      rw [hgLast]
      exact Conc.cons _ _ _ _ hv0 hv1 hv hKConc

theorem actual_bridge_realization {γ:C(I₀,X)}{F₀ F₁ J:Set X}{L:List C(I₀,X)}
    (h:BridgeCuts γ F₀ F₁ J 0 1 L)(hPr:Proper F₀ γ):
    ∃b:C(I₀,X),Conc J L b∧Hom F₀ b γ:=by
  have hOld:∀u∈Ioo (0:I₀) 1,γ u∉F₀:=fun u hu=>hPr.2.2 u (ne_of_gt hu.1) (ne_of_lt hu.2)
  obtain ⟨f,hf0,hf1,_,hf,K,hK0,hKe,hKi,hC⟩:=actual_bridge_interval h hOld
  have hH:Hom F₀ (γ.comp f) (K.curry 1):=hom_iff.2 ⟨K,fun t=>congrFun (congrArg DFunLike.coe hK0) t,
    fun _=>rfl,fun s=>⟨(hKe s).1.symm ▸ hPr.1,(hKe s).2.symm ▸ hPr.2.1,hKi s⟩⟩
  exact ⟨K.curry 1,hC,hH.symm.trans (proper_reparam hPr f hf0 hf1 hf)⟩
end GeneralMultibrot.ActualPrimitiveBlockRealization

#print axioms GeneralMultibrot.ActualPrimitiveBlockRealization.actual_ordered_bridge_cuts
#print axioms GeneralMultibrot.ActualPrimitiveBlockRealization.actual_bridge_realization

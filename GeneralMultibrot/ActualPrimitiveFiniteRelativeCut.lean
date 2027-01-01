/- RECONSTRUCTED unverified. Literal affine finite-order relative
homotopy composition. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCutGlueRecovery
@[expose] public section
noncomputable section
open Set Topology Function
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitivePhysicalBlockConc
open GeneralMultibrot.ActualPrimitiveFixedCutGlueRecovery
namespace GeneralMultibrot.ActualPrimitiveFiniteRelativeCut
set_option Elab.async false
set_option maxHeartbeats 2600000
local notation "I₀"=>unitInterval
section GenericAffine
variable {X:Type*}[TopologicalSpace X]
variable {U V:Set X}(g:ℝ→X)(t:ℕ→ℝ)

def affinePath (a b:ℝ)(h:ContinuousOn g (Icc a b))(hab:a≤b):C(I₀,X):=
  ⟨fun u:I₀=>g (a+(u:ℝ)*(b-a)),h.comp_continuous (by fun_prop)
    (by intro u;change a+(u:ℝ)*(b-a)∈Icc a b
        constructor <;> nlinarith [mul_nonneg u.2.1 (sub_nonneg.2 hab),mul_nonneg (sub_nonneg.2 u.2.2) (sub_nonneg.2 hab)])⟩
@[simp] theorem affinePath_zero(a b:ℝ)(h:ContinuousOn g (Icc a b))(hab:a≤b):
    affinePath g a b h hab 0=g a:=by simp [affinePath]
@[simp] theorem affinePath_one(a b:ℝ)(h:ContinuousOn g (Icc a b))(hab:a≤b):
    affinePath g a b h hab 1=g b:=by simp [affinePath]
lemma affine_maps (a b:ℝ)(h:ContinuousOn g (Icc a b))(hab:a≤b)
    (hX:MapsTo g (Icc a b) U):∀u,affinePath g a b h hab u∈U:=by
  intro u
  apply hX
  change a+(u:ℝ)*(b-a)∈Icc a b
  constructor <;> nlinarith [mul_nonneg u.2.1 (sub_nonneg.2 hab),mul_nonneg (sub_nonneg.2 u.2.2) (sub_nonneg.2 hab)]

end GenericAffine

-- Both RouteOrder.cut and RouteOrder.Hom are intrinsically universe zero.
-- The affine path constructor itself remains universe-polymorphic.
variable {X:Type}[TopologicalSpace X][T2Space X]
variable {U V:Set X}(g:ℝ→X)(t:ℕ→ℝ)

theorem affinePath_coe_cut (a b:ℝ)(h:ContinuousOn g (Icc a b))(hab:a≤b):
    (affinePath g a b h hab:I₀→X)=GeneralMultibrot.RouteOrder.cut g a b:=rfl

theorem relative_hom_ends {a b:C(I₀,X)}(h:GeneralMultibrot.RouteOrder.Hom (X:=X) U ({a 0}:Set X) ({a 1}:Set X) a b):
    b 0=a 0∧b 1=a 1:=by
  obtain ⟨H,_,_,he₀,he₁,_,h1⟩:=h.exists_map
  exact ⟨(h1 0).symm.trans (he₀ 1),(h1 1).symm.trans (he₁ 1)⟩

theorem actual_finite_relative_cuts (n:ℕ)(ht:StrictMonoOn t (Iic n))
    (hc:ContinuousOn g (Icc (t 0) (t n)))(hX:MapsTo g (Icc (t 0) (t n)) U)
    (hEnd:g (t 0)∈V)
    (hLocal:∀i<n,∃v:C(I₀,X),(∀u,v u∈V)∧
      GeneralMultibrot.RouteOrder.Hom (X:=X) U ({g (t i)}:Set X) ({g (t (i+1))}:Set X)
        (GeneralMultibrot.RouteOrder.cut g (t i) (t (i+1))) v):
    ∃v:C(I₀,X),(∀u,v u∈V)∧
      GeneralMultibrot.RouteOrder.Hom (X:=X) U ({g (t 0)}:Set X) ({g (t n)}:Set X)
        (GeneralMultibrot.RouteOrder.cut g (t 0) (t n)) v:=by
  induction n with
  | zero=>
    refine ⟨constantPath (g (t 0)),fun _=>hEnd,?_⟩
    have he:GeneralMultibrot.RouteOrder.cut g (t 0) (t 0)=(constantPath (g (t 0)):I₀→X):=by ext u;simp [GeneralMultibrot.RouteOrder.cut,constantPath]
    rw [he]
    exact GeneralMultibrot.RouteOrder.Hom.refl (X:=X) continuous_const
      (fun _=>hX ⟨le_rfl,le_rfl⟩) rfl rfl
  | succ n ih=>
    have h01:t 0≤t n:=ht.monotoneOn (mem_Iic.2 (Nat.zero_le (n+1))) (mem_Iic.2 (Nat.le_succ n)) (Nat.zero_le n)
    have h12:t n<t (n+1):=ht (mem_Iic.2 (Nat.le_succ n)) (show n+1∈Iic (n+1) from mem_Iic.2 le_rfl) (Nat.lt_succ_self n)
    have h02:t 0<t (n+1):=h01.trans_lt h12
    have hSub:Icc (t 0) (t n)⊆Icc (t 0) (t (n+1)):=Icc_subset_Icc le_rfl h12.le
    have hSub':Icc (t n) (t (n+1))⊆Icc (t 0) (t (n+1)):=Icc_subset_Icc h01 le_rfl
    obtain ⟨v,hv,hHom⟩:=ih (ht.mono (Iic_subset_Iic.2 (Nat.le_succ _)))
      (hc.mono hSub) (hX.mono_left hSub) (fun i hi=>hLocal i (hi.trans (Nat.lt_succ_self _)))
    obtain ⟨w,hw,hW⟩:=hLocal n (Nat.lt_succ_self _)
    let a:=affinePath g (t 0) (t n) (hc.mono hSub) h01
    let b:=affinePath g (t n) (t (n+1)) (hc.mono hSub') h12.le
    let γ:=affinePath g (t 0) (t (n+1)) hc h02.le
    have ha:GeneralMultibrot.RouteOrder.Hom (X:=X) U ({a 0}:Set X) ({a 1}:Set X) a v:=by simpa only [a,affinePath_zero,affinePath_one,affinePath_coe_cut] using hHom
    have hb:GeneralMultibrot.RouteOrder.Hom (X:=X) U ({b 0}:Set X) ({b 1}:Set X) b w:=by simpa only [b,affinePath_zero,affinePath_one,affinePath_coe_cut] using hW
    have e:a 1=b 0:=by simp [a,b]
    have e':v 1=w 0:=((relative_hom_ends ha).2.trans e).trans (relative_hom_ends hb).1.symm
    let u:=par (t 0) (t (n+1)) (t n)
    have hSplit:=split_class γ (affine_maps g (t 0) (t (n+1)) hc h02.le hX) u
    have hA:restrictPath γ 0 u=a:=by
      apply DFunLike.coe_injective
      rw [←par_left h02]
      exact affine_restrict h02 ⟨le_rfl,h02.le⟩ ⟨h01,h12.le⟩ (fun _=>rfl)
    have hB:restrictPath γ u 1=b:=by
      apply DFunLike.coe_injective
      rw [←par_right h02]
      exact affine_restrict h02 ⟨h01,h12.le⟩ ⟨h02.le,le_rfl⟩ (fun _=>rfl)
    have hGlue : join (restrictPath γ 0 u) (restrictPath γ u 1) (by simp)=join a b e:=by
      ext s
      change GeneralMultibrot.PrimitiveKahnSource.g3 (restrictPath γ 0 u:I₀→X)
        (constantPath (restrictPath γ 0 u 1):I₀→X) (restrictPath γ u 1:I₀→X) (3*(s:ℝ)-1)=
        GeneralMultibrot.PrimitiveKahnSource.g3 (a:I₀→X) (constantPath (a 1):I₀→X) (b:I₀→X) (3*(s:ℝ)-1)
      rw [hA,hB]
    have hSp:GeneralMultibrot.RouteOrder.Hom (X:=X) U ({γ 0}:Set X) ({γ 1}:Set X) γ (join a b e):=by rw [hGlue] at hSplit;exact hSplit
    have hJoin:=hom_join e e' ha hb
    have hJoin':GeneralMultibrot.RouteOrder.Hom (X:=X) U ({γ 0}:Set X) ({γ 1}:Set X) (join a b e) (join v w e'):=by simpa [a,b,γ] using hJoin
    exact ⟨join v w e',join_maps e' hv hw,by simpa only [γ,affinePath_zero,affinePath_one,affinePath_coe_cut] using hSp.trans hJoin'⟩
end GeneralMultibrot.ActualPrimitiveFiniteRelativeCut

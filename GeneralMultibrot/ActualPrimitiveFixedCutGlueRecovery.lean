/- RECONSTRUCTED unverified: finite actual relative-endpoint
concatenation without selecting unrelated endpoint classes. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalBlockConc
@[expose] public section
noncomputable section
open Set Topology Function
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitivePhysicalBlockConc
namespace GeneralMultibrot.ActualPrimitiveFixedCutGlueRecovery
set_option Elab.async false
set_option maxHeartbeats 2700000
local notation "I₀"=>unitInterval
section GenericJoin
variable {X:Type*}[TopologicalSpace X][T2Space X]
def constantPath(x:X):C(I₀,X):=⟨fun _=>x,continuous_const⟩
def join(a b:C(I₀,X))(h:a 1=b 0):C(I₀,X):=glue a (constantPath (a 1)) b rfl h
theorem join_zero(a b:C(I₀,X))(h:a 1=b 0):join a b h 0=a 0:=glue_zero _ _
theorem join_one(a b:C(I₀,X))(h:a 1=b 0):join a b h 1=b 1:=glue_one _ _
theorem join_maps {U:Set X}{a b:C(I₀,X)}(h:a 1=b 0)
    (ha:∀t,a t∈U)(hb:∀t,b t∈U):∀t,join a b h t∈U:=by
  intro t
  rcases glue_cases (a:=a) (e:=constantPath (a 1)) (b:=b) rfl h t with
    ⟨v,he,_⟩|⟨v,he⟩|⟨v,he,_⟩ <;> rw [show join a b h t=_ from he]
  · exact ha v
  · exact ha 1
  · exact hb v

end GenericJoin

-- RouteOrder.Hom is declared with X : Type (universe zero).
-- The underlying path constructors above retain their original polymorphism.
variable {X:Type}[TopologicalSpace X][T2Space X]
theorem hom_join {U:Set X}{a a' b b':C(I₀,X)} (h:a 1=b 0)(h':a' 1=b' 0)
    (ha:GeneralMultibrot.RouteOrder.Hom (X:=X) U ({a 0}:Set X) ({a 1}:Set X) a a')
    (hb:GeneralMultibrot.RouteOrder.Hom (X:=X) U ({b 0}:Set X) ({b 1}:Set X) b b'):
    GeneralMultibrot.RouteOrder.Hom (X:=X) U ({a 0}:Set X) ({b 1}:Set X) (join a b h) (join a' b' h'):=by
  obtain ⟨A,hAc,hAm,hA0,hA1,hAl,hAr⟩:=ha.exists_map
  obtain ⟨B,hBc,hBm,hB0,hB1,hBl,hBr⟩:=hb.exists_map
  let AC:C(I₀×I₀,X):=⟨A,hAc⟩
  let BC:C(I₀×I₀,X):=⟨B,hBc⟩
  let E:C(I₀×I₀,X):=⟨fun _=>a 1,continuous_const⟩
  have e₀:∀s,AC.curry s 1=E.curry s 0:=fun s=>hA1 s
  have e₁:∀s,E.curry s 1=BC.curry s 0:=fun s=>h.trans (hB0 s).symm
  have hGc:=g3_cont (Y:=I₀) AC.continuous E.continuous BC.continuous e₀ e₁
  let H:C(I₀×I₀,X):=⟨fun z=>g3 (AC.curry z.1) (E.curry z.1) (BC.curry z.1) (3*(z.2:ℝ)-1),
    hGc.comp (f:=fun z:I₀×I₀=>(z.1,3*(z.2:ℝ)-1)) (by fun_prop)⟩
  have hs(s:I₀):H.curry s=glue (AC.curry s) (E.curry s) (BC.curry s) (e₀ s) (e₁ s):=rfl
  have hM(z:I₀×I₀):H z∈U:=by
    change (H.curry z.1) z.2∈U
    rw [hs]
    rcases glue_cases (e₀ z.1) (e₁ z.1) z.2 with ⟨v,he,_⟩|⟨v,he⟩|⟨v,he,_⟩ <;> rw [he]
    · exact hAm (z.1,v)
    · exact hAl 1 ▸ hAm (0,1)
    · exact hBm (z.1,v)
  have hStart(s:I₀):H (s,0)=a 0:=by
    change (H.curry s) 0=a 0
    rw [hs,glue_zero];exact hA0 s
  have hFinish(s:I₀):H (s,1)=b 1:=by
    change (H.curry s) 1=b 1
    rw [hs,glue_one];exact hB1 s
  have hL:H.curry 0=join a b h:=by
    ext t
    change g3 (fun u=>A (0,u)) (fun _=>a 1) (fun u=>B (0,u)) (3*(t:ℝ)-1)=
      g3 (a:I₀→X) (fun _=>a 1) (b:I₀→X) (3*(t:ℝ)-1)
    unfold g3
    split_ifs
    · exact hAl _
    · rfl
    · exact hBl _
  have hR:H.curry 1=join a' b' h':=by
    have hEq:a 1=a' 1:=((hAr 1).symm.trans (hA1 1)).symm
    ext t
    change g3 (fun u=>A (1,u)) (fun _=>a 1) (fun u=>B (1,u)) (3*(t:ℝ)-1)=
      g3 (a':I₀→X) (fun _=>a' 1) (b':I₀→X) (3*(t:ℝ)-1)
    unfold g3
    split_ifs
    · exact hAr _
    · exact hEq
    · exact hBr _
  have hHom:=GeneralMultibrot.RouteOrder.Hom.of_map (X:=X) H.continuous hM
    (fun s=>show H (s,0)∈({a 0}:Set X) from hStart s)
    (fun s=>show H (s,1)∈({b 1}:Set X) from hFinish s)
  simpa only [show (fun t=>H (0,t))=(H.curry 0:I₀→X) from rfl,
    show (fun t=>H (1,t))=(H.curry 1:I₀→X) from rfl,hL,hR] using hHom

theorem route_reparam {U:Set X}(γ:C(I₀,X))(hγ:∀t,γ t∈U)
    (f:C(I₀,I₀))(h0:f 0=0)(h1:f 1=1):
    GeneralMultibrot.RouteOrder.Hom (X:=X) U ({γ 0}:Set X) ({γ 1}:Set X) γ (γ.comp f):=by
  let H:I₀×I₀→X:=fun z=>γ (lerpParam z.2 (f z.2) z.1)
  have hc:Continuous H:=γ.continuous.comp (by
    apply Continuous.subtype_mk
    change Continuous (fun z:I₀×I₀=>(1-(z.1:ℝ))*(z.2:ℝ)+(z.1:ℝ)*(f z.2:ℝ))
    fun_prop)
  have hEnd0(s:I₀):H (s,0)=γ 0:=by
    change γ (lerpParam 0 (f 0) s)=γ 0
    rw [h0,show lerpParam (0:I₀) 0 s=0 from Subtype.ext (by simp [lerpParam])]
  have hEnd1(s:I₀):H (s,1)=γ 1:=by
    change γ (lerpParam 1 (f 1) s)=γ 1
    rw [h1,show lerpParam (1:I₀) 1 s=1 from Subtype.ext (by simp [lerpParam])]
  have hh:=GeneralMultibrot.RouteOrder.Hom.of_map (X:=X) hc (fun _=>hγ _)
    (fun s=>show H (s,0)∈({γ 0}:Set X) from hEnd0 s)
    (fun s=>show H (s,1)∈({γ 1}:Set X) from hEnd1 s)
  have hL : (fun t:I₀=>H (0,t))=(γ:I₀→X):=by
    funext t
    change γ (lerpParam t (f t) 0)=γ t
    rw [lerp_zero]
  have hR : (fun t:I₀=>H (1,t))=((γ.comp f):I₀→X):=by
    funext t
    change γ (lerpParam t (f t) 1)=γ (f t)
    rw [lerp_one]
  rw [hL,hR] at hh
  exact hh

theorem split_class {U:Set X}(γ:C(I₀,X))(hγ:∀t,γ t∈U)(u:I₀):
    GeneralMultibrot.RouteOrder.Hom (X:=X) U ({γ 0}:Set X) ({γ 1}:Set X) γ
      (join (restrictPath γ 0 u) (restrictPath γ u 1) (by simp)):=by
  let f:=join (lerpParam 0 u) (lerpParam u 1) (by simp)
  have h0:f 0=0:=by simp [f,join_zero]
  have h1:f 1=1:=by simp [f,join_one]
  have h:=route_reparam γ hγ f h0 h1
  have he:γ.comp f=join (restrictPath γ 0 u) (restrictPath γ u 1) (by simp):=by
    ext t
    change γ (g3 _ _ _ _)=g3 _ _ _ _
    unfold g3
    split_ifs <;> rfl
  rwa [he] at h
end GeneralMultibrot.ActualPrimitiveFixedCutGlueRecovery

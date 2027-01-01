/- Exact complex similarity of a genuine recovered unicritical frame.
This transfers the critical-value normalization back to the actual
coefficient-normalized parameter germ without an unproved jet
identity. The filled set transforms literally. -/
module
public import GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveRecoveryDiskPower
open GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
namespace GeneralMultibrot.ActualPrimitiveRecoveryFrameScale
set_option maxHeartbeats 2200000

def scaledSet (a:ℂ)(U:Set ℂ):Set ℂ:=(fun z:ℂ=>a*z) ''U

theorem mem_scaledSet_iff {a:ℂ}(ha:a≠0){U:Set ℂ}{w:ℂ}:
    w∈scaledSet a U↔w/a∈U:=by
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa[show a*z/a=z by field_simp]
  · intro hw
    exact ⟨w/a,hw,by field_simp⟩

def scaledDisk {a:ℂ}(ha:a≠0){U:Set ℂ}{q:ℂ}(A:RecoveryDisk U q):
    RecoveryDisk (scaledSet a U) (a*q):=by
  let ψ:ℂ→ℂ:=fun w=>A.ψ (w/a)
  let φ:ℂ→ℂ:=fun z=>a*A.φ z
  have hP:MapsTo (fun w:ℂ=>w/a) (scaledSet a U) U:=
    fun w hw=>(mem_scaledSet_iff ha).1 hw
  have hψD:DifferentiableOn ℂ ψ (scaledSet a U):=A.ψd.comp (by fun_prop) hP
  have hφD:DifferentiableOn ℂ φ (ball 0 1):=A.φd.const_mul a
  have hψM:MapsTo ψ (scaledSet a U) (ball 0 1):=A.ψb.mapsTo.comp hP
  have hφM:MapsTo φ (ball 0 1) (scaledSet a U):=fun z hz=>mem_image_of_mem _ (A.φb.mapsTo hz)
  have hLeft:∀w∈scaledSet a U,φ (ψ w)=w:=by
    intro w hw
    change a*A.φ (A.ψ (w/a))=w
    rw[A.left _ (hP hw)]
    field_simp
  have hRight:∀z∈ball (0:ℂ) 1,ψ (φ z)=z:=by
    intro z hz
    change A.ψ (a*A.φ z/a)=z
    rw[show a*A.φ z/a=A.φ z by field_simp,A.right z hz]
  have hψB:BijOn ψ (scaledSet a U) (ball 0 1):=by
    refine ⟨hψM,?_,?_⟩
    · intro x hx y hy he
      rw[←hLeft x hx,←hLeft y hy,he]
    · intro y hy
      exact ⟨φ y,hφM hy,hRight y hy⟩
  have hφB:BijOn φ (ball 0 1) (scaledSet a U):=by
    refine ⟨hφM,?_,?_⟩
    · intro x hx y hy he
      rw[←hRight x hx,←hRight y hy,he]
    · intro y hy
      exact ⟨ψ y,hψM hy,hLeft y hy⟩
  exact ⟨ψ,φ,hψD,hφD,hψB,hφB,hLeft,hRight,
    by change A.ψ (a*q/a)=0;rw[show a*q/a=q by field_simp,A.ψ0],
    by simp[φ,A.φ0]⟩

theorem disk_cast_phi {U:Set ℂ}{u v:ℂ}(e:u=v)(C:RecoveryDisk U u)(z:ℂ):
    (e ▸ C : RecoveryDisk U v).φ z=C.φ z:=by
  cases e
  rfl

def scaledMap (a:ℂ)(g:ℂ→ℂ):ℂ→ℂ:=fun z=>a*g (z/a)

def scaledRecoveryFrame {d:ℕ}{g:ℂ→ℂ}(L:RecoveryFrame d g){a:ℂ}(ha:a≠0):
    RecoveryFrame d (scaledMap a g):=by
  let E:=Homeomorph.mulLeft₀ a ha
  have hE(U:Set ℂ):scaledSet a U=E ''U:=rfl
  have hCl:closure (scaledSet a L.U)=scaledSet a (closure L.U):=by
    change closure (E '' L.U)=E ''closure L.U
    exact (E.image_closure _).symm
  let A:RecoveryDisk (scaledSet a L.U) 0:= (mul_zero a) ▸ scaledDisk ha L.source
  let B:RecoveryDisk (scaledSet a L.V) (scaledMap a g 0):=
    (show a*g 0=scaledMap a g 0 by simp[scaledMap]) ▸ scaledDisk ha L.target
  refine ⟨scaledSet a L.U,scaledSet a L.V,by rw[hE];exact E.isOpenMap _ L.Uopen,
    by rw[hE];exact E.isOpenMap _ L.Vopen,?_,?_,A,B,L.ω,L.phase,?_⟩
  · rw[hCl,hE]
    exact L.compact.image E.continuous
  · rw[hCl]
    exact image_mono L.strict
  · intro z hz
    have heA:A.φ z=a*L.source.φ z:=by
      change ((mul_zero a) ▸ scaledDisk ha L.source : RecoveryDisk (scaledSet a L.U) 0).φ z=_
      rw[disk_cast_phi]
      rfl
    have heB:B.φ (L.ω*z^d)=a*L.target.φ (L.ω*z^d):=by
      dsimp[B]
      rw[disk_cast_phi]
      rfl
    rw[heA,heB]
    change a*g (a*L.source.φ z/a)=a*L.target.φ (L.ω*z^d)
    rw[show a*L.source.φ z/a=L.source.φ z by field_simp,L.power z hz]

theorem actual_scaled_recovery_fill {d:ℕ}{g:ℂ→ℂ}(L:RecoveryFrame d g){a:ℂ}(ha:a≠0):
    fill (scaledRecoveryFrame L ha)=scaledSet a (fill L):=by
  have hIter:∀n:ℕ,∀z:ℂ,(scaledMap a g)^[n] (a*z)=a*g^[n] z:=by
    intro n
    induction n with
    | zero=>intro z;simp
    | succ n ih=>
      intro z
      rw[iterate_succ_apply',iterate_succ_apply',ih]
      change a*g (a*g^[n] z/a)=_
      rw[show a*g^[n] z/a=g^[n] z by field_simp]
  ext z
  constructor
  · intro hz
    apply (mem_scaledSet_iff ha).2
    intro n
    have hn:=hz n
    change (scaledMap a g)^[n] z∈scaledSet a L.U at hn
    rw[show z=a*(z/a) by field_simp,hIter] at hn
    obtain ⟨w,hw,he⟩:=hn
    exact (mul_left_cancel₀ ha he)▸hw
  · intro hz
    obtain ⟨w,hw,rfl⟩:=hz
    intro n
    change (scaledMap a g)^[n] (a*w)∈scaledSet a L.U
    rw[hIter]
    exact mem_image_of_mem _ (hw n)

theorem actual_scaled_germ_agreement {a:ℂ}(ha:a≠0){P G:ℂ→ℂ}{O U:Set ℂ}
    (hEq:EqOn P G (U∩O)):
    EqOn (scaledMap a P) (scaledMap a G) (scaledSet a U∩scaledSet a O):=by
  intro z hz
  unfold scaledMap
  rw[hEq ⟨(mem_scaledSet_iff ha).1 hz.1,(mem_scaledSet_iff ha).1 hz.2⟩]

end GeneralMultibrot.ActualPrimitiveRecoveryFrameScale

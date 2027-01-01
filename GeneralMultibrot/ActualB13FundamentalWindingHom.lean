/- Signed integer winding as a genuine based fundamental-group
homomorphism. On actual literal peripheral paths it has the
previous proved winding column. Used only to generate the
abelianization, not to classify multipuncture homotopy. -/
module
public import GeneralMultibrot.ActualB13MeridianWindingColumn
public import GeneralMultibrot.ActualB13SingleBushClassReflection
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
@[expose] public section
noncomputable section
open Set Topology Metric Function Complex CategoryTheory
open Filter hiding join
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.UnboundedOuterBoundaryGraph (wind_int)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000
local notation "I₁"=>Icc (0:ℝ) 1

def fullRealPath {O:Set ℂ}{p q:O}(γ:Path p q):ℝ→ℂ:=fun t=>(γ.extend t:O)

theorem fullRealPath_spec {O:Set ℂ}{p q:O}(γ:Path p q):
    FullPath O (p:ℂ) (q:ℂ) (fullRealPath γ):=
  ⟨(continuous_subtype_val.comp γ.continuous_extend).continuousOn,
    fun t _=>(γ.extend t).2,by simp[fullRealPath],by simp[fullRealPath]⟩

theorem fullRealPath_subtype {O:Set ℂ}{p q:O}(γ:Path p q):
    fullPathSubtype (fullRealPath_spec γ) p.2 q.2=γ:=by
  apply Path.ext
  funext t
  exact Path.extend_apply γ t.2

theorem actual_full_real_path_homotopic_class {O:Set ℂ}{p:O}
    {γ η:Path p p}(he:γ.Homotopic η):
    Lnd O (fullRealPath γ) (fullRealPath η):=by
  apply actual_path_homotopic_full_lnd (fullRealPath_spec γ) (fullRealPath_spec η) p.2 p.2
  rw[fullRealPath_subtype,fullRealPath_subtype]
  exact he

theorem actual_full_real_path_missing_point {O:Set ℂ}{p:O}
    {x:ℂ}(hx:x∉O)(γ:Path p p):
    FullPath ({x}ᶜ) (p:ℂ) (p:ℂ) (fullRealPath γ):=
  ⟨(fullRealPath_spec γ).1,fun t ht he=>hx ((mem_singleton_iff.1 he) ▸ (γ.extend t).2),
    (fullRealPath_spec γ).2.2⟩

def pathWindInt {O:Set ℂ}{p:O}{x:ℂ}(hx:x∉O)(γ:Path p p):ℤ:=
  (wind_int (fullRealPath_spec γ).1
    ((fullRealPath_spec γ).2.2.1.trans (fullRealPath_spec γ).2.2.2.symm)
    (q:=x) (fun t ht h=>hx (h ▸ (γ.extend t).2))).choose

theorem pathWindInt_spec {O:Set ℂ}{p:O}{x:ℂ}(hx:x∉O)(γ:Path p p):
    wind (fullRealPath γ) x=(pathWindInt hx γ:ℂ):=
  (wind_int (fullRealPath_spec γ).1
    ((fullRealPath_spec γ).2.2.1.trans (fullRealPath_spec γ).2.2.2.symm)
    (q:=x) (fun t ht h=>hx (h ▸ (γ.extend t).2))).choose_spec

theorem pathWindInt_homotopic {O:Set ℂ}{p:O}{x:ℂ}(hx:x∉O)
    {γ η:Path p p}(h:γ.Homotopic η):
    pathWindInt hx γ=pathWindInt hx η:=by
  have C:=actual_full_real_path_homotopic_class h
  have hG:=fullRealPath_spec γ
  have e:=actual_full_lnd_wind_eq C (hG.2.1 oI)
    (hG.2.2.1.trans hG.2.2.2.symm) hx
  rw[pathWindInt_spec hx γ,pathWindInt_spec hx η] at e
  exact_mod_cast e

theorem pathWindInt_refl {O:Set ℂ}{p:O}{x:ℂ}(hx:x∉O):
    pathWindInt hx (Path.refl p)=0:=by
  have hpn:(p:ℂ)-x≠0:=sub_ne_zero.2 (fun he=>hx (he ▸ p.2))
  have hL(t:ℝ)(ht:t∈I₁):exp (Complex.log ((p:ℂ)-x))=fullRealPath (Path.refl p) t-x:=by
    rw[Complex.exp_log hpn]
    simp[fullRealPath]
  have e:=wind_eq (L:=fun _=>Complex.log ((p:ℂ)-x)) continuousOn_const hL
  simp only[sub_self,pathWindInt_spec hx (Path.refl p)] at e
  have h:((pathWindInt hx (Path.refl p):ℤ):ℂ)=0:=
    (mul_eq_zero.1 e.symm).resolve_left two_pi_I_ne_zero
  exact_mod_cast h

theorem pathWindInt_trans {O:Set ℂ}{p:O}{x:ℂ}(hx:x∉O)(γ η:Path p p):
    pathWindInt hx (γ.trans η)=pathWindInt hx γ+pathWindInt hx η:=by
  have hPath:fullRealPath (γ.trans η)=join (fullRealPath γ) (fullRealPath η):=by
    funext t
    by_cases h:t≤1/2
    · rw[join,if_pos h]
      exact congrArg Subtype.val (Path.extend_trans_of_le_half γ η h)
    · rw[join,if_neg h]
      exact congrArg Subtype.val (Path.extend_trans_of_half_le γ η (le_of_not_ge h))
  have h:=actual_wind_full_join (actual_full_real_path_missing_point hx γ)
    (actual_full_real_path_missing_point hx η)
  rw[←hPath,pathWindInt_spec hx (γ.trans η),pathWindInt_spec hx γ,pathWindInt_spec hx η] at h
  exact_mod_cast h

def quotientPathWindInt {O:Set ℂ}{p:O}{x:ℂ}(hx:x∉O):
    Path.Homotopic.Quotient p p→ℤ:=
  Quotient.lift (pathWindInt hx) (fun _ _ h=>pathWindInt_homotopic hx h)

@[simp] theorem quotientPathWindInt_mk {O:Set ℂ}{p:O}{x:ℂ}(hx:x∉O)(γ:Path p p):
    quotientPathWindInt hx (Path.Homotopic.Quotient.mk γ)=pathWindInt hx γ:=rfl

def actualFundamentalWindHom {O:Set ℂ}(p:O){x:ℂ}(hx:x∉O):
    FundamentalGroup O p→*Multiplicative ℤ where
  toFun z:=Multiplicative.ofAdd (quotientPathWindInt hx z.toPath)
  map_one':=by
    change Multiplicative.ofAdd (pathWindInt hx (Path.refl p))=1
    rw[pathWindInt_refl hx]
    rfl
  map_mul':=by
    intro a b
    obtain ⟨γ,hγ⟩:=Path.Homotopic.Quotient.mk_surjective a.toPath
    obtain ⟨η,hη⟩:=Path.Homotopic.Quotient.mk_surjective b.toPath
    change Multiplicative.ofAdd (quotientPathWindInt hx (b.toPath.trans a.toPath))=
      Multiplicative.ofAdd (quotientPathWindInt hx a.toPath)*
        Multiplicative.ofAdd (quotientPathWindInt hx b.toPath)
    rw[←hγ,←hη]
    change Multiplicative.ofAdd (pathWindInt hx (η.trans γ))=
      Multiplicative.ofAdd (pathWindInt hx γ+pathWindInt hx η)
    rw[pathWindInt_trans hx,add_comm]


/-- On a supplied literal full physical loop this group
homomorphism is exactly the physical continuous-log winding. -/
theorem actualFundamentalWindHom_fullPath
    {O:Set ℂ}{p x:ℂ}(hp:p∈O)(hx:x∉O)
    {g:ℝ→ℂ}(G:FullPath O p p g):
    ((Multiplicative.toAdd (actualFundamentalWindHom (⟨p,hp⟩:O) hx
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fullPathSubtype G hp hp)))):ℤ):ℂ)
      =wind g x:=by
  let γ:=fullPathSubtype G hp hp
  have he:EqOn (fullRealPath γ) g I₁:=by
    intro t ht
    change ((γ.extend t:O):ℂ)=g t
    rw[Path.extend_apply γ ht]
    rfl
  have hG:=G.refl_class.congr he.symm (fun _ _=>rfl)
  have hW:=actual_full_lnd_wind_eq hG
    (by rw[he oI];exact G.2.1 oI)
    (by rw[he zI,he oI,G.2.2.1,G.2.2.2]) hx
  change (pathWindInt hx γ:ℂ)=wind g x
  rw[←pathWindInt_spec hx γ]
  exact hW


end GeneralMultibrot.ActualNormalizedFilledEnd

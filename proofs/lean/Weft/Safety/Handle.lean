/-
`handle` (Track M, stage M9 part 1, step A).

A `handle` terminator pushes a `handle` mark, then a frame of the handled body on top
of the mark. The mark has no cell, so a frame invariant stays when a mark goes below the
frame (`inv_marks`).
-/
import Weft.Safety.Native
import Weft.Safety.Entry
import Weft.Safety.SiteBinds
import Weft.Safety.Term

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- Each frame of `ms` has no cell (a `handle` mark). -/
def NoCells (ms : List SFrame) : Prop := ∀ w ∈ ms, ∀ l : LocalId, w.cellOf l = none

theorem noCells_marks {s : State} {ms : List SFrame} (h : MarkList s ms) : NoCells ms := by
  rcases h with rfl | ⟨i, c, o, rfl⟩ | ⟨k, rfl, -⟩ | ⟨k, rfl⟩ | ⟨k, h, rfl⟩ | ⟨si, rfl, -⟩
  · intro w hw; cases hw
  all_goals intro w hw l; rw [List.mem_singleton.mp hw]; rfl

/-- A frame invariant stays when frames with no cell go below the frame. -/
theorem inv_marks {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd s f c i) (rest ms : List SFrame) (hfr : s.frames = .code f :: rest)
    (hms : NoCells ms) :
    FrameInv tys bd { s with frames := .code f :: (ms ++ rest) } f c i := by
  refine inv_keepT h ⟨_, rfl⟩ (fun _ _ _ => ⟨keeps_of_eq rfl, rfl⟩) h.ksz ?_
    (fun _ _ _ _ _ => keeps_of_eq rfl) ?_ (fun _ hc => ⟨keeps_of_eq rfl, hc⟩)
    (fun _ _ _ => linKeepAt_of_eq rfl)
  · intro b ⟨w, hw, y, hy⟩
    rw [hfr] at hw
    exact ⟨w, List.mem_append_right ms hw, y, hy⟩
  · refine own_cells h.own rfl rfl rfl (fun a ha => .inl ?_) (linsUp_of_eq rfl)
    rcases ha with ⟨w, hw, y, hy⟩ | hk
    · refine .inl ⟨w, ?_, y, hy⟩
      rw [hfr]
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_cons_self ..
      rcases List.mem_append.mp hw with hw | hw
      · rw [hms w hw y] at hy; cases hy
      · exact List.mem_cons_of_mem _ hw
    · exact .inr hk

end Weft.Safety

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- The frame invariant does not read the capability locals of the body. -/
theorem inv_noCaps {tys : Tys} {cb : Body} {s : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys { cb with caps := #[] } s f c i) : FrameInv tys cb s f c i :=
  ⟨h.top, h.noEnv, h.live, h.distinct, h.cell, h.init, h.refs, h.ksz, h.fsz, h.csz, h.own,
    h.vecs, h.vrefs, h.owns, h.fns, h.konts, h.scps, h.tsks.cast rfl rfl, h.lent, h.flatv, h.itrs, h.srefs, h.kmall⟩

theorem envViews_plain {cb : Body} (h : ∀ l, isEnvL cb l = false) (caps : Array Addr) :
    envViews cb caps = [] := by
  unfold envViews
  have : ∀ (xs : List Nat) (acc : List (LocalId × Array Addr)),
      xs.foldl (fun vs l => if isEnvL cb l = true then (l, caps) :: vs else vs) acc = acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons x xs ih => intro acc; simp only [List.foldl_cons, h x]; exact ih acc
  exact this _ _

/-- A local of a body whose locals are plain or upvar locals is not an environment
local. -/
theorem isEnvL_plainUp {cb : Body}
    (h : ∀ l < cb.locals.size, plainKind (cb.locals[l]?.map (·.kind)) = true ∨ upvarL cb l = true)
    (l : LocalId) : isEnvL cb l = false := by
  by_cases hl : l < cb.locals.size
  · have := h l hl
    revert this
    unfold isEnvL upvarL
    generalize cb.locals[l]?.map (·.kind) = ok
    rcases ok with _ | k
    · simp
    · cases k <;> simp [plainKind]
  · unfold isEnvL; rw [Array.getElem?_eq_none (Nat.not_lt.mp hl)]; rfl

/-- One step of the loop of `mkFrame` over the locals of a body whose locals are plain or
upvar locals: an upvar local gets the cell of its source in the site frame `f`. -/
theorem foldl_upFrame (cb : Body) (f : Frame) (xs : List LocalId) (c : Array (Option Addr))
    (v : List (LocalId × Array Addr)) (s : State) :
    xs.foldl (fun p l => ((upStep cb f p.1.1 l, p.1.2), p.2)) ((c, v), s) =
      ((xs.foldl (upStep cb f) c, v), s) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons]; exact ih _

/-- The proof of the loop of `mkFrame` over the locals of body `cb`, whose locals are plain
or upvar locals (`h`), with the binds of the site frame `f`: each step is `upStep`. -/
macro "up_loop " h:ident cb:ident f:ident : tactic => `(tactic| (
    intro l hl bs st
    have hlt := List.mem_range.mp hl
    have hlk := siteBinds_lookup $cb $f l
    rw [ite_eq_left hlt] at hlk
    unfold upStep
    rcases $h l hlt with h | h
    · have hu : upOf $cb l = none := by
        cases e : upOf $cb l with
        | none => rfl
        | some x =>
          have h' := upvarL_of_upOf e
          revert h h'
          unfold upvarL
          generalize Option.map (fun x => x.kind) ($cb).locals[l]? = ok
          rcases ok with _ | k
          · simp
          · cases k <;> simp [plainKind]
      rw [hu]
      revert h
      generalize Option.map (fun x => x.kind) ($cb).locals[l]? = ok
      rcases ok with _ | k
      · intro; rfl
      · cases k <;> first | (intro; rfl) | simp [plainKind]
    · obtain ⟨x, hx⟩ := upOf_of_upvarL h
      rw [hx]
      rw [hx] at hlk
      have hk : ($cb).locals[l]?.map (·.kind) = some (.Upvar x) := by
        unfold upOf at hx
        revert hx
        generalize Option.map (fun x => x.kind) ($cb).locals[l]? = ok
        rcases ok with _ | k
        · simp
        · cases k <;> simp
      simp only [hk, hlk, Option.map_some]
      rfl))

/-- The frame of a handled body `b` at its entry with no lent cell: new cells for the
result and for the capability local `capL`, at the heap size `n` and the next address. -/
def hFrame0 (b : BodyId) (cb : Body) (henv : HEnv) (capL : LocalId) (n : Nat) : Frame :=
  { body := b, block := cb.entry, stmt := 0,
    cells := ((Array.replicate cb.locals.size none).set! cb.ret (some n)).set! capL (some (n + 1)),
    views := [], henv := henv }

/-- The frame of a handled body `b` at its entry: `hFrame0` with the lent cells of the
site frame `f` for the upvar locals. -/
def hFrame (b : BodyId) (cb : Body) (henv : HEnv) (capL : LocalId) (n : Nat) (f : Frame) : Frame :=
  lendAll (hFrame0 b cb henv capL n) (sitePairs cb f)

/-- `mkFrame` of a body with no parameter and one capability local `capL` (a handled
body, M9), with the binds of the site frame `f`: the result local and the capability local
get new cells, and the upvar locals the cells of the site. -/
theorem run_mkFrameCap (env : Env) (b : BodyId) (cb : Body) (henv : HEnv) (c : Val) (s : State)
    (f : Frame)
    (hb : env.prog.bodies[b]? = some cb) (hpar : parsOf cb = []) (e0 : EffectId) (capL : LocalId)
    (hcaps : cb.caps = #[(e0, capL)]) (hkont : cb.kont = none)
    (hloc : ∀ l < cb.locals.size, plainKind (cb.locals[l]?.map (·.kind)) = true ∨
      upvarL cb l = true)
    (hret : cb.ret < cb.locals.size) (hcl : capL < cb.locals.size) (hreg : NoRegion env b) :
    StateT.run (ExceptT.run (mkFrame env b [] henv (binds := siteBinds cb f)
      (capVal := some c))) s =
      (.ok (hFrame b cb henv capL s.heap.size f), allocState (allocState s .moved) c) := by
  unfold mkFrame
  simp only [run_bind, body, hb, run_pure]
  split
  · rename_i h; rw [bne_iff_ne] at h; exact absurd (congrArg List.length hpar) h
  rw [run_bind, run_forIn_st _ _ _ (fun x p => argStep x p) (fun a b s => by
    unfold argStep; split <;> rfl)]
  dsimp only
  rw [foldl_argStep_size, Array.size_replicate]
  simp only [hret, ↓reduceIte]
  simp only [run_bind, run_alloc, hcaps, hkont, List.zip_nil_right, List.foldl_nil]
  have hcap : ∀ (a : Array (Option Addr)) (s' : State), capL < a.size →
      StateT.run (ExceptT.run (forIn #[(e0, capL)] a (fun x (__s : Array (Option Addr)) =>
        if x.snd < __s.size then (do
          let __do_lift ← alloc c
          pure (ForInStep.yield (__s.set! x.snd (some __do_lift))) : M (ForInStep (Array (Option Addr))))
        else pure (ForInStep.yield __s)))) s' =
        (.ok (a.set! capL (some s'.heap.size)), allocState s' c) := by
    intro a s' h
    rw [← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil, h, ↓reduceIte, run_bind, run_alloc]
    rfl
  rw [hcap _ _ (by simp [hcl])]
  dsimp only
  rw [run_forIn_st_mem' _ _ _ (fun l p => ((upStep cb f p.1.1 l, p.1.2), p.2))]
  · rw [foldl_upFrame]
    have hc : List.filterMap (fun r => if (r.body == b) = true then Option.map (fun x => (x, r.value)) r.env_local
        else none) env.prog.regions.toList = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro r hr
      simp [hreg r hr]
    simp only [hc]
    have hsz : (allocState s Val.moved).heap.size = s.heap.size + 1 := by simp [allocState]
    rw [hsz]
    have hu := upStep_lendAll cb f (hFrame0 b cb henv capL s.heap.size) (by simp [hFrame0])
    rw [hFrame, lendAll_eq, lendAll_lent, ← hu, sitePairs_lent]
    simp [hFrame0]
    rfl
  · up_loop hloc cb f

/-- The binds of body `b` at the site frame `g`: the cells of the sources of its upvar
locals. -/
def bodyBinds (env : Env) (b : BodyId) (g : Frame) : List (LocalId × Bind) :=
  match env.prog.bodies[b]? with
  | some cb => siteBinds cb g
  | none => []

/-- The clauses of a `handle` mark of handler `hd` that frame `g` makes: the binds of a
clause body are cells of `g`. -/
def siteClauses (env : Env) (hd : HandlerDecl) (g : Frame) : List Clause :=
  hd.clauses.toList.foldl
    (fun acc x => acc ++ [{ op := x.1, body := x.2, binds := bodyBinds env x.2 g }]) []

theorem foldl_snoc_map {α β} (g : α → β) (l : List α) (acc : List β) :
    l.foldl (fun acc x => acc ++ [g x]) acc = acc ++ l.map g := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih => simp [ih]

/-- A clause of the mark of a handler is a clause of the handler (M9 step B.2), with the
binds of its body at the site frame. -/
theorem mem_siteClauses {env : Env} {hd : HandlerDecl} {g : Frame} {cl : Clause}
    (h : cl ∈ siteClauses env hd g) :
    (cl.op, cl.body) ∈ hd.clauses.toList ∧ cl.binds = bodyBinds env cl.body g := by
  unfold siteClauses at h
  rw [foldl_snoc_map (fun x : OpIdx × BodyId =>
    ({ op := x.1, body := x.2, binds := bodyBinds env x.2 g } : Clause))] at h
  simp only [List.nil_append, List.mem_map] at h
  obtain ⟨⟨op, b⟩, hm, rfl⟩ := h
  exact ⟨hm, rfl⟩

/-- The clauses `c` of a `handle` mark of handler `hd` above the frames `bl`: a frame `g0`
made them (`siteClauses`), its cells are cells of a frame of `bl`, and they are good
sources for the upvar locals of each clause body (`LendOk`). The mark can move away from
the frame that made it (a `resume` puts it on the frame of a clause), but that frame
stays below the mark. -/
def ClausesOk (env : Env) (tys : Tys) (s : State) (hd : HandlerDecl) (c : List Clause)
    (bl : List SFrame) : Prop :=
  ∃ g0 : Frame, c = siteClauses env hd g0 ∧
    (∀ p ∈ hd.clauses.toList, ∀ cbb, env.prog.bodies[p.2]? = some cbb → LendOk tys cbb s g0) ∧
    ∃ w ∈ bl, ∀ (x : LocalId) (a : Addr), g0.cells[x]? = some (some a) → w.cellOf x = some a

/-- A site keeps `LendOk` when the cells of the site frame keep their values or the
shapes of their values. -/
theorem LendOk.keep {tys : Tys} {cb : Body} {s s' : State} {f : Frame} (h : LendOk tys cb s f)
    (hk : ∀ (x : LocalId) (a : Addr), f.cells[x]? = some (some a) → Keeps s s' a) :
    LendOk tys cb s' f :=
  ⟨h.site, h.src, fun l x a hu ha => by
    obtain ⟨k, v, hkd, hv, hvk⟩ := h.val l x a hu ha
    obtain ⟨v', hv', hvk'⟩ := keeps_valOk (hk x a ha) hv hvk
    exact ⟨k, v', hkd, hv', hvk'⟩, h.distinct⟩

/-- The clauses of a mark stay good in a new state where the cells of the frames below
keep their values, with more frames below. -/
theorem ClausesOk.keep {env : Env} {tys : Tys} {s s' : State} {hd : HandlerDecl} {c : List Clause}
    {bl bl' : List SFrame} (h : ClausesOk env tys s hd c bl)
    (hk : ∀ w ∈ bl, ∀ (x : LocalId) (a : Addr), w.cellOf x = some a → Keeps s s' a)
    (hs : ∀ w ∈ bl, w ∈ bl') : ClausesOk env tys s' hd c bl' := by
  obtain ⟨g0, hc, hl, w, hw, hwc⟩ := h
  exact ⟨g0, hc, fun p hp cbb hb => (hl p hp cbb hb).keep fun x a ha => hk w hw x a (hwc x a ha),
    w, hs w hw, hwc⟩

/-- The state after a `handle` of handler `hd` from the top frame `f` (frames below:
`fs`): the frame waits, a `handle` mark with the clauses
`cls` goes on top of it, and the frame of the handled
body goes on top of the mark (`hFrame`). -/
def handleState (s : State) (f : Frame) (fs : List SFrame) (dest : Place) (next : BlockId)
    (hd : HandlerDecl) (cb : Body) (capL : LocalId) (cls : List Clause) : State :=
  let f1 : Frame := { f with pending := some ⟨dest, some next⟩ }
  let s2 : State :=
    { s with nextId := s.nextId + 1
             frames := .handle s.nextId cls f.henv :: .code f1 :: fs }
  let G := hFrame hd.handled cb ((hd.effect, s.nextId) :: f.henv) capL s.heap.size f
  { allocState (allocState s2 .moved) (.cap hd.effect s.nextId) with frames := .code G :: s2.frames }

/-- The conditions on a handled body (M9 part 1, step A): no parameter, one capability
local `capL` of the effect of the handler, plain or upvar locals (step H1: an upvar local
has a lent cell of the frame of the `handle`), and its only foreign locals are upvar locals. -/
structure HandledOk (env : Env) (tys : Tys) (hd : HandlerDecl) (cb : Body) (capL : LocalId) :
    Prop where
  body : env.prog.bodies[hd.handled]? = some cb
  params : cb.params = #[]
  caps : ∃ e0, cb.caps = #[(e0, capL)]
  kont : cb.kont = none
  plain : ∀ l < cb.locals.size, plainKind (cb.locals[l]?.map (·.kind)) = true ∨
    upvarL cb l = true
  foreign : ∀ l, cb.foreign l = true → upvarL cb l = true
  ret : cb.ret < cb.locals.size
  retUp : upvarL cb cb.ret = false
  capLt : capL < cb.locals.size
  capUp : upvarL cb capL = false
  kind : kindOf tys cb capL = some (.cap hd.effect)
  reg : NoRegion env hd.handled
  entry : ∀ blk, cb.blocks[cb.entry]? = some blk → blk.cleanup = false
  /-- The handled body has no environment (it is not a closure body). -/
  envz : envSizeB tys cb = 0

theorem run_forIn_fixed {α β} (xs : List α) (acc : β) (F : α → β → M (ForInStep β))
    (g : α → β → β) (s : State)
    (hF : ∀ a ∈ xs, ∀ b, StateT.run (ExceptT.run (F a b)) s = (.ok (.yield (g a b)), s)) :
    StateT.run (ExceptT.run (forIn xs acc F)) s = (.ok (xs.foldl (fun b a => g a b) acc), s) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons, run_bind, hF a (List.mem_cons_self ..), List.foldl_cons]
    exact ih _ (fun a ha => hF a (List.mem_cons_of_mem _ ha))

/-- A `handle` of a handled body of `HandledOk`: the frame has the site conditions of the
handled body and of each clause body. -/
theorem run_handle {tys : Tys} (env : Env) (bd : Body) (h : HandlerId) (dest : Place) (next : BlockId)
    (u : Option BlockId) (s : State) (f : Frame) (fs : List SFrame) (hd : HandlerDecl) (cb : Body)
    (capL : LocalId) (hfr : s.frames = .code f :: fs) (hh : env.prog.handlers[h]? = some hd)
    (hok : HandledOk env tys hd cb capL) (hsite : SiteOk cb f)
    (hcl : ∀ p ∈ hd.clauses.toList, ∃ cbb, env.prog.bodies[p.2]? = some cbb ∧
      SiteOk cbb f) :
    StateT.run (ExceptT.run (execTerm env bd (.Handle h dest next u))) s =
      (.ok (), handleState s f fs dest next hd cb capL (siteClauses env hd f)) := by
  have ht : TopIs s f := ⟨fs, hfr⟩
  unfold execTerm
  simp only [hh, run_bind, run_top s f ht, run_get, run_modify]
  rw [run_forIn_fixed _ _ _ (fun x acc =>
      acc ++ [{ op := x.1, body := x.2, binds := bodyBinds env x.2 f }]) _
    (fun x hx acc => by
      obtain ⟨cbb, hcb, hpl⟩ := hcl x hx
      simp only [run_bind]
      rw [run_bindsFor env x.2 cbb { s with nextId := s.nextId + 1 } f hcb ⟨fs, hfr⟩ hpl]
      simp only [bodyBinds, hcb]
      rfl)]
  dsimp only
  rw [run_bindsFor env hd.handled cb { s with nextId := s.nextId + 1 } f hok.body ⟨fs, hfr⟩
    hsite]
  dsimp only
  have ht1 : TopIs { s with nextId := s.nextId + 1 } f := ⟨fs, hfr⟩
  unfold await
  simp only [run_bind, run_top _ f ht1, run_setTop _ f _ ht1]
  simp only [push, run_modify]
  obtain ⟨e0, hcaps⟩ := hok.caps
  rw [run_mkFrameCap env hd.handled cb _ _ _ f hok.body (by simp [parsOf, hok.params]) e0 capL hcaps hok.kont hok.plain hok.ret
    hok.capLt hok.reg]
  dsimp only
  unfold pushCode enterBlock enterAt
  simp only [push, run_bind, run_modify]
  rw [run_top _ _ ⟨_, rfl⟩]
  dsimp only
  simp only [hFrame, hFrame0, lendAll_body, lendAll_block]
  have hr : env.prog.regions.toList.find? (fun r => r.body == hd.handled &&
      r.blocks.contains cb.entry) = none := by
    rw [List.find?_eq_none]; intro r hr; simp [hok.reg r hr]
  rw [hr]
  simp only [run_pure]
  rw [run_setTop _ _ _ ⟨_, rfl⟩]
  simp only [withTop, hfr, handleState, allocState, hFrame, hFrame0, siteClauses]
  simp only [lendAll_pending, lendAll_views, lendAll_copyEnvs, lendAll_owned, lendAll_henv,
    lendAll_saved, lendAll_chain]
  conv => rhs; rw [lendAll_eq]

theorem HandledOk.isEnv {env : Env} {tys : Tys} {hd : HandlerDecl} {cb : Body} {capL : LocalId}
    (hok : HandledOk env tys hd cb capL) (l : LocalId) : isEnvL cb l = false :=
  isEnvL_plainUp hok.plain l

/-- Body `cb` with no capability local. -/
def noCaps (cb : Body) : Body := { cb with caps := #[] }

/-- The environment where body `b` is `cb`. -/
def envWith (env : Env) (b : BodyId) (cb : Body) : Env :=
  { env with prog := { env.prog with bodies := env.prog.bodies.set! b cb } }

theorem isEnvL_plain {cb : Body}
    (h : ∀ l < cb.locals.size, plainKind (cb.locals[l]?.map (·.kind)) = true) (l : LocalId) :
    isEnvL cb l = false := by
  unfold isEnvL
  by_cases hl : l < cb.locals.size
  · have := h l hl
    revert this
    generalize cb.locals[l]?.map (·.kind) = ok
    rcases ok with _ | k
    · simp
    · cases k <;> simp [plainKind]
  · rw [Array.getElem?_eq_none (Nat.not_lt.mp hl)]; rfl

/-- The handled body with no capability local is a body of `EntryBase` in the environment
where it is the body of the handler. -/
theorem handled_entryBase {env : Env} {tys : Tys} {hd : HandlerDecl} {cb : Body} {capL : LocalId}
    (hok : HandledOk env tys hd cb capL) :
    EntryBase (envWith env hd.handled (noCaps cb)) hd.handled (noCaps cb) := by
  have hlt : hd.handled < env.prog.bodies.size := lt_of_getElem? hok.body
  refine ⟨?_, fun l hl => ?_, rfl, hok.kont, hok.isEnv _, fun l h => .inr (hok.foreign l h),
    hok.ret, fun r hr => hok.reg r hr, hok.entry, hok.retUp⟩
  · simp [envWith, Array.set!_eq_setIfInBounds, hlt]
  · have : l ∈ cb.params.toList := hl
    rw [hok.params] at this; cases this

/-- The entry state of the handled body with no capability local has no value. -/
theorem entryI_noCaps_none {env : Env} {tys : Tys} {hd : HandlerDecl} {cb : Body} {capL : LocalId}
    (hok : HandledOk env tys hd cb capL) (l : LocalId) : (entryI (noCaps cb)).has l = false := by
  cases h : (entryI (noCaps cb)).has l with
  | false => rfl
  | true =>
    exfalso
    have h' := h
    rw [entryI, upClear_has, envClear_has] at h'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'
    obtain ⟨hne, hc⟩ := entryInit_has _ l h'.1.1
    have hcE : (entryC (noCaps cb)).has l = true := by
      rw [entryC, upClear_has, envClear_has, hc]
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨hok.isEnv l, h'.2⟩
    rcases entry_has _ _ _ (handled_entryBase hok) l hcE with hp | hp
    · simp [parsOf, noCaps, hok.params] at hp
    · exact hne hp

/-- `(a.push x).set! a.size y` is `a.push y`. -/
theorem push_set_last {α} (a : Array α) (x y : α) : (a.push x).set! a.size y = a.push y := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds (by simp at h2 ⊢; omega)]
    by_cases e : a.size = i
    · subst e; simp
    · have : i < a.size := by simp at h2; omega
      simp [e, Array.getElem_push, this]

/-- The frame invariant does not read `nextId`. -/
theorem inv_nextId {tys : Tys} {bd : Body} {s : State} {f : Frame} {c i : Cells} (n : Nat)
    (h : FrameInv tys bd s f c i) : FrameInv tys bd { s with nextId := n } f c i :=
  ⟨h.top, h.noEnv, h.live, h.distinct, h.cell, h.init, h.refs, h.ksz, h.fsz, h.csz,
    own_eq h.own rfl rfl rfl rfl (linsUp_of_eq rfl), h.vecs, h.vrefs, h.owns, h.fns, h.konts, h.scps, h.tsks.cast rfl rfl, h.lent, h.flatv, h.itrs, h.srefs, h.kmall⟩

/-- The cells at the entry of a handled body with no lent cell: the cells of the analysis
with the capability local. -/
def hEntryC0 (cb : Body) (capL : LocalId) : Cells := (entryC (noCaps cb)).run [.live capL]

/-- The values at the entry of a handled body with no lent cell: only the capability
local. -/
def hEntryI0 (cb : Body) (capL : LocalId) : Cells :=
  ((entryI (noCaps cb)).run [.kill capL]).run (setOps capL)

/-- The cells at the entry of a handled body: `hEntryC0` and the upvar locals. -/
def hEntryC (cb : Body) (capL : LocalId) : Cells := (hEntryC0 cb capL).run (upOps cb)

/-- The values at the entry of a handled body: the capability local and the upvar
locals. -/
def hEntryI (cb : Body) (capL : LocalId) : Cells := (hEntryI0 cb capL).run (upOps cb)

/-- A `handle` (`run_handle`) gives the frame of the handled body the frame invariant
with the cells and the values at the entry (`hEntryC`, `hEntryI`); its cells are new cells
of its own and lent cells of the frame `f` of the `handle`, and the old cells keep their
values. -/
theorem handle_entry (env : Env) (tys : Tys) (s : State) (f : Frame) (fs : List SFrame)
    (dest : Place) (next : BlockId) (hd : HandlerDecl) (cb : Body) (capL : LocalId)
    (hfr : s.frames = .code f :: fs) (hok : HandledOk env tys hd cb capL)
    (hks : s.kept.size ≤ s.heap.size) (hown : OwnInv s) (hlt : ∀ a, IsCell s a → a < s.heap.size)
    (hlend : LendOk tys cb s f) (cls : List Clause) :
    let R := handleState s f fs dest next hd cb capL cls
    let G := hFrame hd.handled cb ((hd.effect, s.nextId) :: f.henv) capL s.heap.size f
    FrameInv tys cb R G (hEntryC cb capL) (hEntryI cb capL) ∧
    R.frames = .code G :: .handle s.nextId cls f.henv ::
      .code { f with pending := some ⟨dest, some next⟩ } :: fs ∧
    s.heap.size ≤ R.heap.size ∧
    (∀ a : Addr, a < s.heap.size → R.heap[a]? = s.heap[a]? ∧ R.kept.getD a false = s.kept.getD a false ∧
      R.capture.getD a false = s.capture.getD a false) ∧
    (∀ (l : LocalId) (a : Addr), G.cells[l]? = some (some a) →
      (l ∉ G.lent ∧ s.heap.size ≤ a) ∨ (l ∈ G.lent ∧ ∃ x : LocalId, f.cells[x]? = some (some a))) ∧
    R.lins = s.lins := by
  intro R G
  obtain ⟨h1, h2, h3, h4, h5⟩ := entry_inv (envWith env hd.handled (noCaps cb)) tys hd.handled
    (noCaps cb) ((hd.effect, s.nextId) :: f.henv) f dest (some next) [] s fs hfr
    (handled_entryBase hok) hks
    (by simp [parsOf, noCaps, hok.params]) (fun _ h => by simp at h) hown (loose_nil s) hlt #[]
  generalize hS : callState hd.handled (noCaps cb) ((hd.effect, s.nextId) :: f.henv) f dest (some next)
    [] s #[] = S at h1 h2 h3 h4 h5
  generalize hG0 : entryFrame hd.handled (noCaps cb) ((hd.effect, s.nextId) :: f.henv)
    (argCells (noCaps cb) [] (withTop s { f with pending := some ⟨dest, some next⟩ })) #[] = G0
    at h1 h2 h5
  have hI : capL < (entryI (noCaps cb)).size := by rw [size_entryI]; exact hok.capLt
  have L := live_inv_st tys (noCaps cb) S G0 _ _ capL h1 hI
    (by simp [freeOf, entryI_noCaps_none hok]) (hok.isEnv capL)
    (by simp [capFree, entryI_noCaps_none hok]) (by rw [← hG0]; simp [entryFrame]) hok.capUp
  have hcl : capL < G0.cells.size := h1.fsz ▸ hI
  have hcell : ({ G0 with cells := G0.cells.set! capL (some S.heap.size) } : Frame).cells[capL]? =
      some (some S.heap.size) := by
    show (G0.cells.set! capL (some S.heap.size))[capL]? = _
    rw [cells_set _ _ _ _ hcl]; simp
  have St := store_inv L capL S.heap.size hcell (.cap hd.effect) hok.kind (.cap hd.effect s.nextId) rfl
    (by rw [size_run]; exact hI)
  have hfr2 : (storeCell (withTop (allocState S .moved)
      { G0 with cells := G0.cells.set! capL (some S.heap.size) }) S.heap.size
      (.cap hd.effect s.nextId)).frames =
      .code { G0 with cells := G0.cells.set! capL (some S.heap.size) } ::
        .code { f with pending := some ⟨dest, some next⟩ } :: fs := by
    simp [storeCell, withTop, allocState, h2]
  have M := inv_noCaps (inv_nextId (s.nextId + 1) (inv_marks St _ [.handle s.nextId cls f.henv]
    hfr2 (noCells_marks (s := s) (.inr (.inl ⟨_, _, _, rfl⟩)))))
  have hSh : S.heap = s.heap.push (some .moved) := by
    rw [← hS]; simp [callState, argCells, allocState, heap_withTop]
  have eG1 : ({ G0 with cells := G0.cells.set! capL (some S.heap.size) } : Frame) =
      hFrame0 hd.handled cb ((hd.effect, s.nextId) :: f.henv) capL s.heap.size := by
    rw [← hG0, hSh]
    simp [hFrame0, entryFrame, argCells, heap_withTop]
    exact ⟨rfl, rfl, envViews_plain (cb := noCaps cb) hok.isEnv #[]⟩
  generalize hG1 : ({ G0 with cells := G0.cells.set! capL (some S.heap.size) } : Frame) = G1 at M eG1
  let f1 : Frame := { f with pending := some ⟨dest, some next⟩ }
  let R1 : State := { { storeCell (withTop (allocState S .moved) G1) S.heap.size
      (.cap hd.effect s.nextId) with
        frames := .code G1 :: ([SFrame.handle s.nextId cls f.henv] ++
          SFrame.code f1 :: fs) } with nextId := s.nextId + 1 }
  have eG : G = lendAll G1 (sitePairs cb f) := by rw [eG1]; rfl
  have eR : R = withTop R1 (lendAll G1 (sitePairs cb f)) := by
    rw [← eG]
    have hSs : S.heap.size = s.heap.size + 1 := by rw [hSh]; simp
    simp only [R1]
    rw [hSs, eG1]
    rw [← hS]
    have hp := push_set_last (s.heap.push (some Val.moved)) (some Val.moved)
      (some (Val.cap hd.effect s.nextId))
    simp only [Array.size_push, Array.set!_eq_setIfInBounds] at hp
    simp [R, G, handleState, callState, argCells, allocState, withTop, hfr, storeCell, hp]
    rfl
  have hRh : R.heap = (s.heap.push (some .moved)).push (some (.cap hd.effect s.nextId)) := by
    simp [R, handleState, allocState]
  have hR1h : R1.heap = R.heap := by rw [eR, heap_withTop]
  have hG1c : ∀ j : LocalId, G1.cells[j]? = (((Array.replicate cb.locals.size (none : Option Addr)).set! cb.ret
      (some s.heap.size)).set! capL (some (s.heap.size + 1)))[j]? := by
    intro j; rw [eG1]; rfl
  have hG1l : G1.lent = [] := by rw [eG1]; rfl
  have hold : ∀ a : Addr, a < s.heap.size → R.heap[a]? = s.heap[a]? := fun a ha => by
    rw [hRh]; simp [Array.getElem?_push, Nat.ne_of_lt ha, Nat.ne_of_lt (Nat.lt_succ_of_lt ha)]
  have hni : ∀ r : LocalId, (hEntryI0 cb capL).has r = true →
      (refKindOf tys cb r).isSome = false ∧ (vrefOf tys cb r).isSome = false ∧
      fnOf tys cb r = false ∧ (itrOf tys cb r).isSome = false ∧
      (srefOf tys cb r).isSome = false := by
    intro r hr
    have hr' : r = capL := by
      rw [hEntryI0, has_setOps _ _ _ (by rw [size_run, size_entryI]; exact hok.capLt)] at hr
      split at hr
      · rename_i e; exact e.symm
      · rw [has_kill _ _ _ (by rw [size_entryI]; exact hok.capLt)] at hr
        split at hr
        · cases hr
        · rw [entryI_noCaps_none hok] at hr; cases hr
    subst hr'
    exact ⟨by rw [refKindOf_of_kind hok.kind]; rfl, by rw [vrefOf_of_kind hok.kind]; rfl,
      fnOf_of_kind hok.kind, by rw [itrOf_of_kind hok.kind]; rfl,
        by rw [srefOf_of_kind hok.kind]; rfl⟩
  obtain ⟨B, hcells⟩ := lend_site (s := s) (f := f) (R1 := R1) M hlend
    (fun a ha => by rw [hR1h]; exact hold a ha)
    (fun x a hx => hlt a (.inl ⟨.code f, by rw [hfr]; exact List.mem_cons_self .., x,
      (cellOf_code f x a).mpr hx⟩))
    hG1l (by simp only [size_run, size_entryI]; rfl)
    (fun l a hl => by
      rw [hG1c, cells_set _ _ _ _ (by simp [hok.capLt])] at hl
      split at hl
      · rename_i e
        simp only [Option.some.injEq] at hl
        exact ⟨hl ▸ Nat.le_succ _, e ▸ upOf_none hok.capUp⟩
      rw [cells_set _ _ _ _ (by simp [hok.ret])] at hl
      split at hl
      · rename_i e
        simp only [Option.some.injEq] at hl
        exact ⟨hl ▸ Nat.le_refl _, e ▸ upOf_none hok.retUp⟩
      simp [Array.getElem?_replicate] at hl)
    ⟨.code f1, by simp [R1], fun x a hx => (cellOf_code f1 x a).mpr hx⟩ hni
  refine ⟨by rw [eR, eG]; exact B, by simp [R, G, handleState, allocState], by rw [hRh]; simp; omega,
    fun a ha => ⟨hold a ha, ?_, ?_⟩, fun l a hl => ?_, by simp [R, handleState, allocState]⟩
  · simp only [R, handleState, allocState]
    rw [getD_push_false, getD_push_false]
  · simp only [R, handleState, allocState]
    rw [getD_push_false, getD_push_false]
  · rw [eG] at hl ⊢; exact hcells l a hl

theorem has_foldl_set_mem (xs : List LocalId) (u : Cells) (j : LocalId) (hj : j ∈ xs)
    (hl : j < u.size) : (xs.foldl (fun s l => s.setIfInBounds l true) u).has j = true := by
  induction xs generalizing u with
  | nil => cases hj
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hj with rfl | hj
    · have : ∀ (ys : List LocalId) (v : Cells), j < v.size → v.has j = true →
          (ys.foldl (fun s l => s.setIfInBounds l true) v).has j = true := by
        intro ys
        induction ys with
        | nil => intro v _ h; exact h
        | cons y ys ihy =>
          intro v hv h
          simp only [List.foldl_cons]
          refine ihy _ (by simp [hv]) ?_
          simp only [Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at h ⊢
          split <;> simp_all
      exact this xs _ (by simp [hl]) (by simp [Cells.has, Array.getD_eq_getD_getElem?, hl])
    · exact ih _ hj (by simp [hl])

/-- A local with a cell at the entry of a handled body is its result, its capability
local or an upvar local. -/
theorem handled_entryCells {env : Env} {tys : Tys} {hd : HandlerDecl} {cb : Body} {capL : LocalId}
    (hok : HandledOk env tys hd cb capL) (l : LocalId) (h : cb.entryCells.has l = true) :
    l = cb.ret ∨ l = capL ∨ upvarL cb l = true := by
  unfold Body.entryCells at h
  obtain ⟨e0, hc⟩ := hok.caps
  rcases has_foldl_set _ _ _ h with h | h
  · simp only [Body.entryLocals, hok.params, hc, hok.kont] at h
    simp at h
    rcases h with h | h | ⟨-, hf⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hok.foreign l hf))
  · simp only [Cells.has, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
    split at h <;> simp at h

theorem size_hEntryC0 (cb : Body) (capL : LocalId) : (hEntryC0 cb capL).size = cb.locals.size := by
  rw [hEntryC0, size_run, size_entryC]; rfl

theorem size_hEntryI0 (cb : Body) (capL : LocalId) : (hEntryI0 cb capL).size = cb.locals.size := by
  rw [hEntryI0, size_run, size_run, size_entryI]; rfl

theorem size_hEntryC (cb : Body) (capL : LocalId) : (hEntryC cb capL).size = cb.locals.size := by
  rw [hEntryC, size_run, size_hEntryC0]

theorem size_hEntryI (cb : Body) (capL : LocalId) : (hEntryI cb capL).size = cb.locals.size := by
  rw [hEntryI, size_run, size_hEntryI0]

/-- The cells of the analysis at the entry of a handled body are cells of `hEntryC`. -/
theorem sub_hEntryC {env : Env} {tys : Tys} {hd : HandlerDecl} {cb : Body} {capL : LocalId}
    (hok : HandledOk env tys hd cb capL) {t : Cells} (ht : Cells.Sub t cb.entryCells) :
    Cells.Sub t (hEntryC cb capL) := by
  refine ⟨by rw [ht.1, size_entryCells, size_hEntryC], fun i hi hti => ?_⟩
  have hc := ht.2 i hi hti
  have hsz : (entryC (noCaps cb)).size = cb.locals.size := size_entryC _
  rw [hEntryC, has_upOps cb _ (size_hEntryC0 cb capL)]
  rcases handled_entryCells hok i hc with rfl | rfl | hu
  · have hR : (entryC (noCaps cb)).has cb.ret = true := by
      rw [entryC, upClear_has, envClear_has]
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨⟨has_foldl_set_mem _ _ _ (by simp [Body.entryLocals, noCaps]) (by simp [hok.ret, noCaps]),
        hok.isEnv _⟩, hok.retUp⟩
    rw [hEntryC0, has_live_mono _ _ _ hR]; simp
  · rw [hEntryC0, has_live _ _ _ (by rw [hsz]; exact hok.capLt)]; simp
  · obtain ⟨x, hx⟩ := upOf_of_upvarL hu
    simp [hx]

/-- The values of the analysis at the entry of a handled body are values of `hEntryI`. -/
theorem sub_hEntryI {env : Env} {tys : Tys} {hd : HandlerDecl} {cb : Body} {capL : LocalId}
    (hok : HandledOk env tys hd cb capL) {t : Cells} (ht : Cells.Sub t cb.entryInit) :
    Cells.Sub t (hEntryI cb capL) := by
  refine ⟨by rw [ht.1, size_entryInit, size_hEntryI], fun i hi hti => ?_⟩
  obtain ⟨hne, hc⟩ := entryInit_has cb i (ht.2 i hi hti)
  rw [hEntryI, has_upOps cb _ (size_hEntryI0 cb capL)]
  rcases handled_entryCells hok i hc with rfl | rfl | hu
  · exact absurd rfl hne
  · rw [hEntryI0, has_setOps _ _ _ (by rw [size_run, size_entryI]; exact hok.capLt)]
    simp
  · obtain ⟨x, hx⟩ := upOf_of_upvarL hu
    simp [hx]

end Weft.Safety

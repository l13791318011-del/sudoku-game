/* ================================================================
   绿荫数独 · app.js
   功能：唯一解题目生成 / 填错提醒 / 数字备选 / 进度存档
   ================================================================ */
(function () {
  'use strict';

  /* ---------------- 常量 ---------------- */
  const DIFFS = {
    easy:   { name: '入门', clues: [45, 50] },
    medium: { name: '进阶', clues: [36, 40] },
    hard:   { name: '困难', clues: [30, 33] },
    expert: { name: '专家', clues: [25, 28] }
  };

  const KEY_AUTO  = 'green_sudoku_autosave_v1';
  const KEY_SLOTS = 'green_sudoku_slots_v1';
  const KEY_OPTS  = 'green_sudoku_options_v1';
  const KEY_STATS = 'green_sudoku_stats_v1';
  const MAX_SLOTS = 8;

  const BITVAL = {};
  for (let v = 1; v <= 9; v++) BITVAL[1 << v] = v;

  /* ---------------- 工具函数 ---------------- */
  const rowOf = i => (i / 9) | 0;
  const colOf = i => i % 9;
  const boxOf = i => (((i / 9) | 0) / 3 | 0) * 3 + ((i % 9) / 3 | 0);

  function popcount(x) { let c = 0; while (x) { x &= x - 1; c++; } return c; }
  function randInt(a, b) { return a + Math.floor(Math.random() * (b - a + 1)); }
  function shuffle(arr) {
    for (let i = arr.length - 1; i > 0; i--) {
      const j = Math.floor(Math.random() * (i + 1));
      const t = arr[i]; arr[i] = arr[j]; arr[j] = t;
    }
    return arr;
  }
  function fmtTime(sec) {
    const s = Math.max(0, Math.floor(sec));
    const h = (s / 3600) | 0, m = ((s % 3600) / 60) | 0, ss = s % 60;
    const p = n => String(n).padStart(2, '0');
    return h > 0 ? h + ':' + p(m) + ':' + p(ss) : p(m) + ':' + p(ss);
  }

  /* 预计算每格的关联格（同行同列同宫） */
  const PEERS = [];
  for (let i = 0; i < 81; i++) {
    const set = new Set();
    for (let j = 0; j < 81; j++) {
      if (j === i) continue;
      if (rowOf(j) === rowOf(i) || colOf(j) === colOf(i) || boxOf(j) === boxOf(i)) set.add(j);
    }
    PEERS.push([...set]);
  }

  /* 所有单元（9 行 + 9 列 + 9 宫）的格索引，用于“隐单元”扫描 */
  const UNITS = [];
  for (let r = 0; r < 9; r++) {
    const row = [], col = [];
    for (let c = 0; c < 9; c++) { row.push(r * 9 + c); col.push(c * 9 + r); }
    UNITS.push(row, col);
  }
  for (let br = 0; br < 3; br++) for (let bc = 0; bc < 3; bc++) {
    const box = [];
    for (let dr = 0; dr < 3; dr++) for (let dc = 0; dc < 3; dc++) box.push((br * 3 + dr) * 9 + (bc * 3 + dc));
    UNITS.push(box);
  }

  /* ---------------- 生成器 / 求解器 ---------------- */
  function solvedGrid() {
    const b = new Array(81).fill(0);
    const rows = new Int16Array(9), cols = new Int16Array(9), boxes = new Int16Array(9);

    function rec(i) {
      if (i === 81) return true;
      const r = rowOf(i), c = colOf(i), k = boxOf(i);
      let mask = ~(rows[r] | cols[c] | boxes[k]) & 0x3FE;
      const opts = [];
      while (mask) { const bit = mask & -mask; opts.push(bit); mask ^= bit; }
      shuffle(opts);
      for (let n = 0; n < opts.length; n++) {
        const bit = opts[n];
        b[i] = BITVAL[bit];
        rows[r] |= bit; cols[c] |= bit; boxes[k] |= bit;
        if (rec(i + 1)) return true;
        rows[r] ^= bit; cols[c] ^= bit; boxes[k] ^= bit;
        b[i] = 0;
      }
      return false;
    }
    rec(0);
    return b;
  }

  /* 统计解的个数（最多数到 limit 个就停） */
  function countSolutions(grid, limit) {
    const b = grid.slice();
    const rows = new Int16Array(9), cols = new Int16Array(9), boxes = new Int16Array(9);
    for (let i = 0; i < 81; i++) {
      const v = b[i];
      if (v) { const bit = 1 << v; rows[rowOf(i)] |= bit; cols[colOf(i)] |= bit; boxes[boxOf(i)] |= bit; }
    }
    let count = 0;

    function rec() {
      let best = -1, bestMask = 0, bestCnt = 10;
      for (let i = 0; i < 81; i++) {
        if (b[i]) continue;
        const mask = ~(rows[rowOf(i)] | cols[colOf(i)] | boxes[boxOf(i)]) & 0x3FE;
        const cnt = popcount(mask);
        if (cnt < bestCnt) { bestCnt = cnt; best = i; bestMask = mask; if (cnt <= 1) break; }
      }
      if (best === -1) { count++; return count >= limit; }
      if (bestCnt === 0) return false;

      const r = rowOf(best), c = colOf(best), k = boxOf(best);
      let m = bestMask;
      while (m) {
        const bit = m & -m; m ^= bit;
        b[best] = BITVAL[bit];
        rows[r] |= bit; cols[c] |= bit; boxes[k] |= bit;
        const stop = rec();
        b[best] = 0;
        rows[r] ^= bit; cols[c] ^= bit; boxes[k] ^= bit;
        if (stop) return true;
      }
      return false;
    }
    rec();
    return count;
  }

  /* 挖洞生成唯一解题目（中心对称挖法） */
  function makePuzzle(diff) {
    const solution = solvedGrid();
    const puzzle = solution.slice();
    const target = randInt(DIFFS[diff].clues[0], DIFFS[diff].clues[1]);
    const order = shuffle([...Array(81).keys()]);
    let given = 81;

    for (let n = 0; n < order.length && given > target; n++) {
      const i = order[n], j = 80 - i;
      if (puzzle[i] === 0 && puzzle[j] === 0) continue;
      const vi = puzzle[i], vj = puzzle[j];
      const drop = i === j ? (vi ? 1 : 0) : (vi ? 1 : 0) + (vj ? 1 : 0);
      puzzle[i] = 0; puzzle[j] = 0;
      if (countSolutions(puzzle, 2) !== 1) { puzzle[i] = vi; puzzle[j] = vj; }
      else given -= drop;
    }
    return { puzzle, solution, given };
  }

  /* ---------------- 状态 ---------------- */
  const S = {
    difficulty: 'medium',
    puzzle: [], solution: [], board: [],
    notes: [], hinted: [], auto: [],
    selected: null,
    notesMode: false,
    mistakes: 0, hintsUsed: 0,
    elapsed: 0, paused: false, finished: false,
    history: [],
    startTs: 0
  };

  const OPT = { check: true, highlight: true, autoClean: true, autoFill: false };

  /* ---------------- DOM ---------------- */
  const $ = id => document.getElementById(id);
  const boardEl = $('board');
  const padEl = $('pad');
  const cells = [];

  function buildBoard() {
    const frag = document.createDocumentFragment();
    for (let i = 0; i < 81; i++) {
      const cell = document.createElement('div');
      cell.className = 'cell';
      cell.dataset.i = i;
      cell.setAttribute('role', 'gridcell');

      const val = document.createElement('span');
      val.className = 'val';
      cell.appendChild(val);

      const notes = document.createElement('div');
      notes.className = 'notes';
      const bs = [];
      for (let n = 1; n <= 9; n++) {
        const b = document.createElement('b');
        b.textContent = n;
        notes.appendChild(b);
        bs.push(b);
      }
      cell.appendChild(notes);

      cells.push({ el: cell, val, notes: bs });
      frag.appendChild(cell);
    }
    boardEl.appendChild(frag);

    boardEl.addEventListener('click', e => {
      const t = e.target.closest('.cell');
      if (!t || S.paused) return;
      selectCell(+t.dataset.i);
    });
  }

  function buildPad() {
    const frag = document.createDocumentFragment();
    for (let n = 1; n <= 9; n++) {
      const b = document.createElement('button');
      b.type = 'button';
      b.className = 'key';
      b.dataset.num = n;
      b.innerHTML = '<span class="num">' + n + '</span><span class="left"></span>';
      b.addEventListener('pointerdown', e => {
        if (e.pointerType === 'mouse' && e.button !== 0) return; // 仅左键
        drag = { num: n, x: e.clientX, y: e.clientY, moved: false, hover: null };
      });
      frag.appendChild(b);
    }
    padEl.appendChild(frag);
    padEl.addEventListener('click', e => {
      if (suppressClick) { suppressClick = false; return; }
      const k = e.target.closest('.key');
      if (!k) return;
      inputNumber(+k.dataset.num);
    });
  }

  /* 拖拽：从数字键盘把数字拖到棋盘格子（兼容鼠标与触摸） */
  let suppressClick = false;
  let drag = null;
  function setupDrag() {
    if (!('PointerEvent' in window)) return;
    let ghost = null;

    const makeGhost = n => {
      const g = document.createElement('div');
      g.className = 'drag-ghost';
      g.textContent = n;
      document.body.appendChild(g);
      return g;
    };
    const cellAt = (x, y) => {
      const el = document.elementFromPoint(x, y);
      return el ? el.closest('.cell') : null;
    };
    const clearHover = () => {
      if (drag && drag.hover) { drag.hover.classList.remove('drop-hover'); drag.hover = null; }
    };

    document.addEventListener('pointermove', e => {
      if (!drag) return;
      if (!drag.moved) {
        const dx = e.clientX - drag.x, dy = e.clientY - drag.y;
        if (dx * dx + dy * dy < 36) return; // 超过 ~6px 才判定为拖拽
        drag.moved = true;
        ghost = makeGhost(drag.num);
        document.body.classList.add('dragging');
      }
      ghost.style.left = e.clientX + 'px';
      ghost.style.top = e.clientY + 'px';

      const cell = cellAt(e.clientX, e.clientY);
      if (drag.hover && drag.hover !== cell) clearHover();
      if (cell && S.puzzle[+cell.dataset.i] === 0 && !S.finished && !S.paused) {
        cell.classList.add('drop-hover');
        drag.hover = cell;
      }
    }, { passive: true });

    const end = () => {
      const wasMoved = drag ? drag.moved : false;
      const num = drag ? drag.num : 0;
      const hoverCell = drag ? drag.hover : null;
      if (ghost) { ghost.remove(); ghost = null; }
      document.body.classList.remove('dragging');
      if (hoverCell) hoverCell.classList.remove('drop-hover');
      drag = null;
      if (!wasMoved) return; // 没移动过 → 视为点击，交由原生 click 处理
      suppressClick = true;  // 抑制随后触发的 click，避免重复填入
      if (hoverCell) inputNumber(num, +hoverCell.dataset.i);
    };
    document.addEventListener('pointerup', end, { passive: true });
    document.addEventListener('pointercancel', () => {
      if (ghost) { ghost.remove(); ghost = null; }
      document.body.classList.remove('dragging');
      clearHover();
      drag = null;
    }, { passive: true });
  }

  /* ---------------- 渲染 ---------------- */
  function render() {
    const sel = S.selected;
    const selRow = sel === null ? -1 : rowOf(sel);
    const selCol = sel === null ? -1 : colOf(sel);
    const selBox = sel === null ? -1 : boxOf(sel);
    const selVal = sel === null ? 0 : S.board[sel];

    /* 实时冲突检测：同一行/列/宫内出现重复数字即标冲突（与“填错提醒”独立，不剧透答案） */
    const conflict = new Array(81).fill(false);
    for (let u = 0; u < UNITS.length; u++) {
      const unit = UNITS[u];
      const first = new Array(10).fill(-1);
      const dups = new Set();
      for (let q = 0; q < 9; q++) {
        const c = unit[q];
        const v = S.board[c];
        if (!v) continue;
        if (first[v] !== -1) dups.add(v);
        else first[v] = c;
      }
      dups.forEach(v => {
        for (let q = 0; q < 9; q++) { const c = unit[q]; if (S.board[c] === v) conflict[c] = true; }
      });
    }

    for (let i = 0; i < 81; i++) {
      const c = cells[i];
      const v = S.board[i];
      const fixed = S.puzzle[i] !== 0;
      let cls = 'cell';

      if (fixed) cls += ' fixed';

      if (OPT.highlight && sel !== null) {
        if (rowOf(i) === selRow || colOf(i) === selCol || boxOf(i) === selBox) cls += ' peer';
        if (selVal && v === selVal) cls += ' same';
      }
      if (OPT.check && v && v !== S.solution[i]) cls += ' wrong';
      if (conflict[i]) cls += ' conflict';
      if (S.hinted[i]) cls += ' hinted';
      if (S.auto[i]) cls += ' auto';
      // 填对的格子：逻辑上仍锁定（不可改），但不再整格高亮，靠绿色数字即可区分
      if (i === sel) cls += ' selected';

      c.el.className = cls;
      c.val.textContent = v ? v : '';

      // 备选数
      const showNotes = !v && S.notes[i].size > 0;
      for (let n = 1; n <= 9; n++) {
        const b = c.notes[n - 1];
        const on = showNotes && S.notes[i].has(n);
        b.className = on ? (OPT.highlight && selVal === n ? 'on hit' : 'on') : '';
      }
    }

    // 数字键剩余量
    const used = new Array(10).fill(0);
    for (let i = 0; i < 81; i++) if (S.board[i]) used[S.board[i]]++;
    padEl.querySelectorAll('.key').forEach(k => {
      const n = +k.dataset.num;
      const left = 9 - used[n];
      k.querySelector('.left').textContent = left > 0 ? left : '✓';
      k.classList.toggle('done', left <= 0);
      k.classList.toggle('notes-on', S.notesMode);
    });

    // 状态栏
    let filled = 0;
    for (let i = 0; i < 81; i++) if (S.board[i]) filled++;
    $('statProgress').textContent = Math.round(filled / 81 * 100) + '%';
    $('statDiff').textContent = DIFFS[S.difficulty].name;
    const mEl = $('statMistakes');
    mEl.textContent = S.mistakes;
    mEl.classList.toggle('has-error', S.mistakes > 0);
    $('statHints').textContent = S.hintsUsed;

    let conf = 0;
    for (let i = 0; i < 81; i++) if (conflict[i]) conf++;
    const cfEl = $('statConflict');
    cfEl.textContent = conf;
    cfEl.classList.toggle('has-conflict', conf > 0);
  }

  function renderTime() { $('statTime').textContent = fmtTime(S.elapsed); }

  /* ---------------- 交互 ---------------- */
  function selectCell(i) {
    S.selected = i;
    render();
  }

  function snapshot() {
    S.history.push({
      board: S.board.slice(),
      notes: S.notes.map(s => [...s]),
      hinted: S.hinted.slice(),
      auto: S.auto.slice(),
      mistakes: S.mistakes
    });
    if (S.history.length > 300) S.history.shift();
  }

  function isLocked(i) {
    if (S.puzzle[i] !== 0) return true;                                       // 题目给定
    if (S.board[i] !== 0 && S.board[i] === S.solution[i]) return true;       // 已填对（手动/提示/自动）
    return false;
  }

  function inputNumber(n, target) {
    if (S.finished || S.paused) return;
    const i = (target !== undefined) ? target : S.selected;
    if (i === null) { toast('先点一个格子'); return; }
    if (isLocked(i)) {
      toast(S.puzzle[i] !== 0 ? '这是题目给定的数字' : '这个数字已填对，不能更改');
      return;
    }
    if (target !== undefined) S.selected = i;

    if (S.notesMode) {
      if (S.board[i]) return;
      snapshot();
      if (S.notes[i].has(n)) S.notes[i].delete(n); else S.notes[i].add(n);
      afterChange(false);
      return;
    }

    if (S.board[i] === n) { // 再按一次取消
      snapshot();
      S.board[i] = 0;
      S.hinted[i] = 0;
      S.auto[i] = 0;
      afterChange(false);
      return;
    }

    snapshot();
    S.board[i] = n;
    S.notes[i].clear();
    S.hinted[i] = 0;
    S.auto[i] = 0;

    if (OPT.autoClean) {
      const ps = PEERS[i];
      for (let k = 0; k < ps.length; k++) S.notes[ps[k]].delete(n);
    }

    const wrong = n !== S.solution[i];
    if (wrong && OPT.check) S.mistakes++;

    afterChange(true);

    // render() 会重写 class，动画类必须在渲染之后添加
    if (!S.finished) {
      cells[i].el.classList.add('pop');
      setTimeout(() => cells[i].el.classList.remove('pop'), 220);
      if (wrong && OPT.check) buzz(i);
    }
  }

  function eraseCell() {
    if (S.finished || S.paused) return;
    const i = S.selected;
    if (i === null) return;
    if (isLocked(i)) return;
    if (!S.board[i] && S.notes[i].size === 0) return;
    snapshot();
    S.board[i] = 0;
    S.notes[i].clear();
    S.hinted[i] = 0;
    S.auto[i] = 0;
    afterChange(false);
  }

  function undo() {
    if (S.finished || S.paused) return;
    const h = S.history.pop();
    if (!h) { toast('没有可撤销的步骤'); return; }
    S.board = h.board;
    S.notes = h.notes.map(a => new Set(a));
    S.hinted = h.hinted;
    S.auto = h.auto;
    S.mistakes = h.mistakes;
    render();
    save();
  }

  function afterChange(checkWin) {
    if (OPT.autoFill) autoFillSingles();
    render();
    save();
    if (checkWin) checkComplete();
  }

  function buzz(i) {
    const el = cells[i].el;
    el.animate(
      [{ transform: 'translateX(0)' }, { transform: 'translateX(-3px)' },
       { transform: 'translateX(3px)' }, { transform: 'translateX(0)' }],
      { duration: 180 }
    );
    if (navigator.vibrate) navigator.vibrate(30);
  }

  function autoNotes() {
    if (S.finished || S.paused) return;
    snapshot();
    for (let i = 0; i < 81; i++) {
      if (S.board[i]) { S.notes[i].clear(); continue; }
      const set = new Set([1, 2, 3, 4, 5, 6, 7, 8, 9]);
      const ps = PEERS[i];
      for (let k = 0; k < ps.length; k++) if (S.board[ps[k]]) set.delete(S.board[ps[k]]);
      S.notes[i] = set;
    }
    if (OPT.autoFill) autoFillSingles();
    render(); save();
    toast('已填充全部候选数字');
  }

  /* 隐单元自动填入：当某个数字（1–9）在其所在的某一行/列/宫里
     只剩唯一一个能放下的空格时，自动落子。
     例：第 3 行里数字 7 还没出现，且整行只有一格能容纳 7（其它空格所在列/宫已被 7 占据），
     则这格必为 7，自动填入。
     连锁扫描：每填一个都可能产生新的隐单元，反复直到稳定。 */
  function autoFillSingles() {
    if (!OPT.autoFill || S.finished || S.paused) return;
    let guard = 0;
    scan:
    while (guard++ < 200) {
      let filled = false;
      for (let u = 0; u < UNITS.length; u++) {
        const unit = UNITS[u];
        const placed = new Array(10).fill(false);
        for (let q = 0; q < 9; q++) { const v = S.board[unit[q]]; if (v) placed[v] = true; }
        for (let d = 1; d <= 9; d++) {
          if (placed[d]) continue;
          let spot = -1, cnt = 0;
          for (let q = 0; q < 9; q++) {
            const c = unit[q];
            if (S.board[c] !== 0) continue;
            const ps = PEERS[c];
            let ok = true;
            for (let k = 0; k < ps.length; k++) if (S.board[ps[k]] === d) { ok = false; break; }
            if (ok) { spot = c; if (++cnt > 1) break; }
          }
          if (cnt === 1) {
            S.board[spot] = d;
            S.notes[spot].clear();
            S.hinted[spot] = 0;
            S.auto[spot] = 1;
            if (OPT.autoClean) {
              const ps = PEERS[spot];
              for (let k = 0; k < ps.length; k++) S.notes[ps[k]].delete(d);
            }
            filled = true;
            break scan; // 盘面已变，从头重新扫描
          }
        }
      }
      if (!filled) break;
    }
  }

  function hint() {
    if (S.finished || S.paused) return;
    const empties = [];
    for (let i = 0; i < 81; i++) if (!S.board[i] || S.board[i] !== S.solution[i]) empties.push(i);
    if (!empties.length) return;
    // 优先提示当前选中的格子
    let target = (S.selected !== null && empties.indexOf(S.selected) >= 0)
      ? S.selected : empties[Math.floor(Math.random() * empties.length)];

    snapshot();
    S.board[target] = S.solution[target];
    S.notes[target].clear();
    S.hinted[target] = 1;
    S.hintsUsed++;
    if (OPT.autoClean) {
      const ps = PEERS[target];
      for (let k = 0; k < ps.length; k++) S.notes[ps[k]].delete(S.board[target]);
    }
    if (OPT.autoFill) autoFillSingles();
    S.selected = target;
    render();
    cells[target].el.classList.add('flash');
    setTimeout(() => cells[target].el.classList.remove('flash'), 620);
    save();
    checkComplete();
  }

  function checkAll() {
    let bad = 0;
    for (let i = 0; i < 81; i++) {
      if (S.board[i] && S.board[i] !== S.solution[i]) {
        bad++;
        cells[i].el.classList.add('wrong');
      }
    }
    if (bad === 0) toast('目前填入的都是对的 👍');
    else {
      toast('有 ' + bad + ' 处填错了', true);
      setTimeout(render, 1600);
    }
  }

  function checkComplete() {
    for (let i = 0; i < 81; i++) if (S.board[i] !== S.solution[i]) return false;
    S.finished = true;
    stopTimer();
    localStorage.removeItem(KEY_AUTO);
    const info = recordWin(S.difficulty, S.elapsed);
    let extra = ' · 最佳 ' + fmtTime(info.best);
    if (info.isRecord) extra += ' 🏆新纪录';
    showOverlay({
      icon: '🎉',
      title: '恭喜完成！',
      text: DIFFS[S.difficulty].name + ' · 用时 ' + fmtTime(S.elapsed)
            + ' · 错误 ' + S.mistakes + ' 次' + (S.hintsUsed ? ' · 提示 ' + S.hintsUsed + ' 次' : '')
            + extra,
      buttons: [
        { label: '再来一局', cls: 'btn btn-primary', fn: () => newGame(S.difficulty) },
        { label: '查看统计', cls: 'btn', fn: () => { hideOverlay(); openStats(); } }
      ]
    });
    return true;
  }

  /* ---------------- 个人统计 ---------------- */
  function defaultStats() {
    const byDiff = {};
    for (const k in DIFFS) byDiff[k] = { count: 0, best: 0 };
    return { v: 1, games: 0, streak: 0, lastDate: '', byDiff };
  }
  function loadStats() {
    try {
      const s = JSON.parse(localStorage.getItem(KEY_STATS) || 'null');
      if (!s || !s.byDiff) return defaultStats();
      for (const k in DIFFS) if (!s.byDiff[k]) s.byDiff[k] = { count: 0, best: 0 };
      if (typeof s.games !== 'number') s.games = 0;
      if (typeof s.streak !== 'number') s.streak = 0;
      if (typeof s.lastDate !== 'string') s.lastDate = '';
      return s;
    } catch (e) { return defaultStats(); }
  }
  function saveStats(s) {
    try { localStorage.setItem(KEY_STATS, JSON.stringify(s)); } catch (e) { /* 忽略 */ }
  }
  function dateStr(d) {
    const p = n => String(n).padStart(2, '0');
    return d.getFullYear() + '-' + p(d.getMonth() + 1) + '-' + p(d.getDate());
  }
  function recordWin(diff, elapsed) {
    const s = loadStats();
    s.games++;
    const b = s.byDiff[diff] || (s.byDiff[diff] = { count: 0, best: 0 });
    b.count++;
    let isRecord = false;
    if (b.best === 0 || elapsed < b.best) { b.best = elapsed; isRecord = true; }
    const today = dateStr(new Date());
    if (s.lastDate === today) { /* 今日已打卡，连续天数不变 */ }
    else if (s.lastDate === dateStr(new Date(Date.now() - 86400000))) s.streak = (s.streak || 0) + 1;
    else s.streak = 1;
    s.lastDate = today;
    saveStats(s);
    return { isRecord, best: b.best, streak: s.streak, games: s.games };
  }
  function renderStats() {
    const s = loadStats();
    let rows = '';
    for (const k of ['easy', 'medium', 'hard', 'expert']) {
      const d = s.byDiff[k] || { count: 0, best: 0 };
      rows += '<tr><td>' + DIFFS[k].name + '</td><td>' + d.count + '</td><td>'
            + (d.best ? fmtTime(d.best) : '—') + '</td></tr>';
    }
    $('statsBody').innerHTML =
      '<div class="stat-grid">'
        + '<div class="stat-box"><b>' + s.games + '</b><span>累计完成</span></div>'
        + '<div class="stat-box"><b>' + s.streak + '</b><span>连续打卡</span></div>'
        + '<div class="stat-box"><b>' + (s.byDiff[S.difficulty] ? s.byDiff[S.difficulty].count : 0) + '</b><span>本难度完成</span></div>'
      + '</div>'
      + '<table class="stats-table">'
        + '<thead><tr><th>难度</th><th>完成次数</th><th>最佳用时</th></tr></thead>'
        + '<tbody>' + (s.games ? rows : '') + '</tbody>'
      + '</table>'
      + (s.games ? '' : '<p class="stats-empty">还没有完成记录，先玩一局吧～</p>');
  }
  function openStats() { renderStats(); $('statsModal').classList.remove('hidden'); }
  function closeStats() { $('statsModal').classList.add('hidden'); }

  /* ---------------- 遮罩 / 提示条 ---------------- */
  function showOverlay(cfg) {
    $('overlayIcon').textContent = cfg.icon;
    $('overlayTitle').textContent = cfg.title;
    $('overlayText').textContent = cfg.text || '';
    const box = $('overlayActions');
    box.innerHTML = '';
    (cfg.buttons || []).forEach(b => {
      const el = document.createElement('button');
      el.type = 'button';
      el.className = b.cls || 'btn';
      el.textContent = b.label;
      el.addEventListener('click', b.fn);
      box.appendChild(el);
    });
    $('overlay').classList.remove('hidden');
  }
  function hideOverlay() { $('overlay').classList.add('hidden'); }

  let toastTimer = null;
  function toast(msg, warn) {
    const t = $('toast');
    t.textContent = msg;
    t.classList.toggle('warn', !!warn);
    t.classList.add('show');
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => t.classList.remove('show'), 1900);
  }

  /* ---------------- 计时 ---------------- */
  let timer = null;
  function startTimer() {
    stopTimer();
    timer = setInterval(() => {
      if (S.paused || S.finished) return;
      S.elapsed++;
      renderTime();
      if (S.elapsed % 5 === 0) save();
    }, 1000);
  }
  function stopTimer() { if (timer) { clearInterval(timer); timer = null; } }

  function togglePause() {
    if (S.finished) return;
    S.paused = !S.paused;
    if (S.paused) {
      showOverlay({
        icon: '⏸',
        title: '已暂停',
        text: '休息一下，进度已保存',
        buttons: [{ label: '继续游戏', cls: 'btn btn-primary', fn: togglePause }]
      });
      save();
    } else hideOverlay();
  }

  /* ---------------- 存档 ---------------- */
  function serialize() {
    return {
      v: 1,
      difficulty: S.difficulty,
      puzzle: S.puzzle,
      solution: S.solution,
      board: S.board,
      notes: S.notes.map(s => [...s]),
      hinted: S.hinted,
      mistakes: S.mistakes,
      hintsUsed: S.hintsUsed,
      elapsed: S.elapsed,
      ts: Date.now()
    };
  }

  function applyData(d) {
    S.difficulty = d.difficulty in DIFFS ? d.difficulty : 'medium';
    S.puzzle = d.puzzle.slice();
    S.solution = d.solution.slice();
    S.board = d.board.slice();
    S.notes = Array.isArray(d.notes)
      ? d.notes.map(a => new Set(a || []))
      : Array.from({ length: 81 }, () => new Set());
    S.hinted = (d.hinted || new Array(81).fill(0)).slice();
    S.auto = new Array(81).fill(0);
    S.mistakes = d.mistakes || 0;
    S.hintsUsed = d.hintsUsed || 0;
    S.elapsed = d.elapsed || 0;
    S.finished = false;
    S.paused = false;
    S.history = [];
    S.selected = null;
    $('difficulty').value = S.difficulty;
    hideOverlay();
    render();
    renderTime();
    startTimer();
    save();
  }

  function save() {
    if (S.finished) return;
    try { localStorage.setItem(KEY_AUTO, JSON.stringify(serialize())); } catch (e) { /* 忽略 */ }
  }

  function loadSlots() {
    try { return JSON.parse(localStorage.getItem(KEY_SLOTS) || '[]'); } catch (e) { return []; }
  }
  function writeSlots(list) {
    try { localStorage.setItem(KEY_SLOTS, JSON.stringify(list)); } catch (e) { toast('存储空间不足', true); }
  }

  function saveSlot() {
    if (S.finished) { toast('本局已完成，无需存档'); return; }
    const list = loadSlots();
    const data = serialize();
    let filled = 0;
    for (let i = 0; i < 81; i++) if (data.board[i]) filled++;
    list.unshift({
      id: 'S' + Date.now(),
      difficulty: S.difficulty,
      ts: data.ts,
      filled: filled,
      elapsed: S.elapsed,
      data: data
    });
    while (list.length > MAX_SLOTS) list.pop();
    writeSlots(list);
    renderSlots();
    toast('已保存到存档');
  }

  function renderSlots() {
    const list = loadSlots();
    const ul = $('slots');
    ul.innerHTML = '';
    if (!list.length) {
      const li = document.createElement('li');
      li.className = 'slots-empty';
      li.textContent = '暂无手动存档（关闭页面也会自动续玩）';
      ul.appendChild(li);
      return;
    }
    list.forEach(item => {
      const d = new Date(item.ts);
      const p = n => String(n).padStart(2, '0');
      const dname = (DIFFS[item.difficulty] || DIFFS.medium).name;
      const li = document.createElement('li');
      li.className = 'slot';
      li.innerHTML =
        '<div class="slot-info">' +
          '<b>' + dname + ' · 已填 ' + item.filled + '/81</b>' +
          '<small>' + (d.getMonth() + 1) + '月' + d.getDate() + '日 ' +
            p(d.getHours()) + ':' + p(d.getMinutes()) + ' · 用时 ' + fmtTime(item.elapsed) + '</small>' +
        '</div>' +
        '<button class="slot-btn slot-load" type="button">载入</button>' +
        '<button class="slot-btn slot-del" type="button" title="删除">✕</button>';

      li.querySelector('.slot-load').addEventListener('click', () => {
        if (hasProgress() && !confirm('当前对局尚未完成，载入存档会覆盖它，继续吗？')) return;
        applyData(item.data);
        save();
        toast('已载入存档');
      });
      li.querySelector('.slot-del').addEventListener('click', () => {
        if (!confirm('删除这个存档？')) return;
        writeSlots(loadSlots().filter(x => x.id !== item.id));
        renderSlots();
      });
      ul.appendChild(li);
    });
  }

  function saveOptions() {
    try { localStorage.setItem(KEY_OPTS, JSON.stringify({
      check: OPT.check, highlight: OPT.highlight,
      autoClean: OPT.autoClean, autoFill: OPT.autoFill
    })); } catch (e) { /* 忽略 */ }
  }
  function loadOptions() {
    try {
      const o = JSON.parse(localStorage.getItem(KEY_OPTS) || '{}');
      if (typeof o.check === 'boolean') OPT.check = o.check;
      if (typeof o.highlight === 'boolean') OPT.highlight = o.highlight;
      if (typeof o.autoClean === 'boolean') OPT.autoClean = o.autoClean;
      if (typeof o.autoFill === 'boolean') OPT.autoFill = o.autoFill;
    } catch (e) { /* 忽略 */ }
    $('optCheck').checked = OPT.check;
    $('optHighlight').checked = OPT.highlight;
    $('optAutoClean').checked = OPT.autoClean;
    $('optAutoFill').checked = OPT.autoFill;
  }

  /* ---------------- 新局 ---------------- */
  function newGame(diff) {
    S.difficulty = diff;
    $('difficulty').value = diff;
    showOverlay({ icon: '🌱', title: '正在生成题目', text: DIFFS[diff].name + ' · 保证唯一解', buttons: [] });

    setTimeout(() => {
      const { puzzle, solution } = makePuzzle(diff);
      S.puzzle = puzzle;
      S.solution = solution;
      S.board = puzzle.slice();
      S.notes = Array.from({ length: 81 }, () => new Set());
      S.hinted = new Array(81).fill(0);
      S.auto = new Array(81).fill(0);
      S.mistakes = 0;
      S.hintsUsed = 0;
      S.elapsed = 0;
      S.finished = false;
      S.paused = false;
      S.history = [];
      S.selected = null;
      hideOverlay();
      render();
      renderTime();
      startTimer();
      save();
    }, 40);
  }

  function restart() {
    if (!S.puzzle.length) return;
    S.board = S.puzzle.slice();
    S.notes = Array.from({ length: 81 }, () => new Set());
    S.hinted = new Array(81).fill(0);
    S.auto = new Array(81).fill(0);
    S.mistakes = 0;
    S.hintsUsed = 0;
    S.elapsed = 0;
    S.finished = false;
    S.paused = false;
    S.history = [];
    S.selected = null;
    hideOverlay();
    render();
    renderTime();
    startTimer();
    save();
    toast('已重开本局');
  }

  /* ---------------- 事件绑定 ---------------- */
  /** 是否有未完成且已经动过的对局 */
  function hasProgress() {
    if (S.finished || !S.puzzle.length) return false;
    for (let i = 0; i < 81; i++) {
      if (S.board[i] !== S.puzzle[i]) return true;
      if (S.notes[i] && S.notes[i].size) return true;
    }
    return false;
  }

  function requestNewGame(diff) {
    if (hasProgress() && !confirm('当前对局还没完成，确定开始新游戏吗？\n（可先点“保存当前进度”留档）')) return false;
    newGame(diff);
    return true;
  }

  function bind() {
    $('btnNew').addEventListener('click', () => requestNewGame($('difficulty').value));

    $('difficulty').addEventListener('change', e => {
      if (!requestNewGame(e.target.value)) e.target.value = S.difficulty; // 取消则还原
    });

    $('btnRestart').addEventListener('click', () => {
      if (confirm('清空所有已填内容，重新做这道题？')) restart();
    });
    $('btnCheck').addEventListener('click', checkAll);
    $('btnPause').addEventListener('click', togglePause);
    $('btnErase').addEventListener('click', eraseCell);
    $('btnUndo').addEventListener('click', undo);
    $('btnHint').addEventListener('click', hint);
    $('btnAutoNotes').addEventListener('click', autoNotes);
    $('btnSaveSlot').addEventListener('click', saveSlot);
    $('btnStats').addEventListener('click', openStats);
    $('statsClose').addEventListener('click', closeStats);
    $('statsBackdrop').addEventListener('click', closeStats);

    $('btnNotes').addEventListener('click', () => {
      S.notesMode = !S.notesMode;
      $('btnNotes').setAttribute('aria-pressed', String(S.notesMode));
      $('notesState').textContent = S.notesMode ? '开' : '关';
      render();
    });

    $('optCheck').addEventListener('change', e => { OPT.check = e.target.checked; saveOptions(); render(); });
    $('optHighlight').addEventListener('change', e => { OPT.highlight = e.target.checked; saveOptions(); render(); });
    $('optAutoClean').addEventListener('change', e => { OPT.autoClean = e.target.checked; saveOptions(); });
    $('optAutoFill').addEventListener('change', e => {
      OPT.autoFill = e.target.checked; saveOptions();
      if (OPT.autoFill) { autoFillSingles(); render(); }
    });

    document.addEventListener('keydown', e => {
      if (e.key === 'Escape' && !$('statsModal').classList.contains('hidden')) { closeStats(); return; }
      if (e.target.tagName === 'SELECT' || e.target.tagName === 'INPUT') return;

      if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'z') { e.preventDefault(); undo(); return; }
      if (e.key >= '1' && e.key <= '9') { e.preventDefault(); inputNumber(+e.key); return; }
      if (e.key === 'Backspace' || e.key === 'Delete' || e.key === '0') { e.preventDefault(); eraseCell(); return; }
      if (e.key.toLowerCase() === 'n') { $('btnNotes').click(); return; }
      if (e.key.toLowerCase() === 'h') { hint(); return; }
      if (e.key === ' ') { e.preventDefault(); togglePause(); return; }

      const moves = { ArrowUp: -9, ArrowDown: 9, ArrowLeft: -1, ArrowRight: 1 };
      if (e.key in moves) {
        e.preventDefault();
        if (S.selected === null) { selectCell(40); return; }
        let i = S.selected;
        const r = rowOf(i), c = colOf(i);
        if (e.key === 'ArrowUp' && r === 0) return;
        if (e.key === 'ArrowDown' && r === 8) return;
        if (e.key === 'ArrowLeft' && c === 0) return;
        if (e.key === 'ArrowRight' && c === 8) return;
        selectCell(i + moves[e.key]);
      }
    });

    document.addEventListener('visibilitychange', () => { if (document.hidden) save(); });
    window.addEventListener('beforeunload', save);
  }

  /* ---------------- 启动 ---------------- */
  function init() {
    buildBoard();
    buildPad();
    setupDrag();
    loadOptions();
    bind();
    renderSlots();

    let resumed = false;
    try {
      const raw = localStorage.getItem(KEY_AUTO);
      if (raw) {
        const d = JSON.parse(raw);
        if (d && d.puzzle && d.solution && d.board) {
          applyData(d);
          resumed = true;
          setTimeout(() => toast('已恢复上次未完成的对局'), 400);
        }
      }
    } catch (e) { /* 忽略损坏的存档 */ }

    if (!resumed) newGame('medium');
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else init();
})();

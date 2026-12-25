CREATE TABLE IF NOT EXISTS scores (
  id        TEXT PRIMARY KEY,
  name      TEXT NOT NULL,
  flag      TEXT NOT NULL,
  score     INTEGER NOT NULL,
  time_str  TEXT NOT NULL,
  ts        INTEGER NOT NULL,
  game_hash TEXT NOT NULL,
  inits     TEXT NOT NULL,
  moves     TEXT NOT NULL,
  ip_key    TEXT NOT NULL,
  card      BLOB
);
CREATE INDEX IF NOT EXISTS idx_scores_rank ON scores (score DESC, ts ASC);
CREATE UNIQUE INDEX IF NOT EXISTS idx_scores_dedup ON scores (name, game_hash);
CREATE INDEX IF NOT EXISTS idx_scores_ip ON scores (ip_key, ts);
